#!/usr/bin/env python3
"""SubHub - personal subscription aggregator with login.

Merges the owner's own subscription URLs into one universal (base64 URI)
subscription and one Clash YAML subscription. Stdlib + PyYAML only.
"""
import base64
import concurrent.futures
import copy
import hashlib
import hmac
import html
import http.client
import ipaddress
import json
import math
import os
import re
import secrets
import socket
import ssl
import sys
import threading
import time
import urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

try:
    import yaml
except ImportError:  # Clash merge disabled without PyYAML
    yaml = None

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
if BASE_DIR not in sys.path:
    sys.path.insert(0, BASE_DIR)  # vendored segno (QR) lives beside app.py
DATA_FILE = os.environ.get("SUBHUB_DATA", os.path.join(BASE_DIR, "data.json"))
PORT = int(os.environ.get("SUBHUB_PORT", "8318"))
ALLOW_PRIVATE = os.environ.get("SUBHUB_ALLOW_PRIVATE") == "1"
TEST_MODE = os.environ.get("SUBHUB_TEST") == "1"
LINK_BASE = os.environ.get("SUBHUB_LINK_BASE", "").rstrip("/")
STALE_SECONDS = 2 * 3600
MAX_FETCH_BYTES = 8 * 1024 * 1024
URI_SCHEMES = ("vmess://", "vless://", "trojan://", "ss://", "ssr://",
               "hysteria2://", "hy2://", "tuic://", "socks://", "http://", "https://")

_lock = threading.Lock()
_refreshing = set()
_refreshing_lock = threading.Lock()
_login_fails = {}
_register_hits = {}
_health_last = {}
_health_lock = threading.Lock()
MAX_BODY_BYTES = 1024 * 1024
MAX_PROBE_ENDPOINTS = 200
HEALTH_COOLDOWN_SECONDS = 60
PREAUTH_TTL_SECONDS = 2 * 3600
TOTP_PENDING_TTL_SECONDS = 600       # unconfirmed setup secret lifetime
TOTP_LOGIN_TTL_SECONDS = 300         # pending-2FA login state lifetime
TOTP_LOGIN_MAX_ATTEMPTS = 5
_2fa_attempts = {}                   # sha256(pending token) -> [count, expiry]
_2fa_lock = threading.Lock()
RATE_DICT_CAP = 10000
MAX_TRAFFIC_BYTES = 10 * 1024 ** 5  # 10 PiB sanity cap for upstream numbers


class _HttpError(Exception):
    def __init__(self, status, message):
        super().__init__(message)
        self.status = status
        self.message = message


def _prune_rate_dict(store, window, now=None):
    """Drop expired timestamps and cap dict size (evict oldest entries)."""
    now = time.time() if now is None else now
    for key in list(store):
        kept = [t for t in store[key] if now - t < window]
        if kept:
            store[key] = kept
        else:
            del store[key]
    if len(store) > RATE_DICT_CAP:
        oldest = sorted(store, key=lambda k: max(store[k]))
        for key in oldest[:len(store) - RATE_DICT_CAP]:
            del store[key]


_WEAK_PASSWORDS = frozenset("""
123456 12345678 123456789 1234567890 1234567 12345 1234 111111 11111111
00000000 123123 123123123 112233 121212 123321 654321 7654321 87654321
987654321 password password1 password123 passw0rd p@ssw0rd qwerty qwerty123
qwertyuiop abc123 abc12345 abcd1234 a123456 1q2w3e4r 1qaz2wsx qazwsx zxcvbnm
admin admin123 administrator root root123 letmein welcome welcome123 monkey
dragon football baseball superman batman trustno1 sunshine master shadow
ashley michael jennifer jordan hunter charlie thomas daniel jessica pepper
iloveyou iloveyou1 princess rockstar nicole computer michelle freedom
whatever qwerty1 123qwe qwe123 qweasdzxc zxcv1234 asdf1234 asdfghjkl
123456a a1234567 aa123456 123456aa 5201314 1314520 woaini520 aaaaaaaa
88888888 66666666 99999999 123456789a changeme default guest test1234
subhub subhub123 airport airport123
""".split())


def is_weak_password(password, username=""):
    """Common / trivially-guessable password check (length rules separate)."""
    if not isinstance(password, str) or not password:
        return True
    lowered = password.lower()
    if lowered in _WEAK_PASSWORDS:
        return True
    if username and lowered == str(username).lower():
        return True
    if len(set(password)) == 1:  # all same character
        return True
    if password.isdigit() and len(password) >= 6:
        diffs = [int(b) - int(a) for a, b in zip(password, password[1:])]
        if all(d == 1 for d in diffs) or all(d == -1 for d in diffs):
            return True  # sequential digits, e.g. 23456789 / 98765432
    return False


def _valid_port(value):
    """Return int port 1-65535 from int/str-digits, else None."""
    if isinstance(value, bool):
        return None
    if isinstance(value, str):
        value = value.strip()
        if not value.isdigit():
            return None
        value = int(value)
    if not isinstance(value, int):
        return None
    return value if 1 <= value <= 65535 else None


def _probe_port_allowed(port):
    return port in (80, 443, 8443) or port >= 1024


def _safe_traffic_value(key, value):
    try:
        if isinstance(value, bool):
            return 0
        number = float(value)
    except (TypeError, ValueError):
        return 0
    if not math.isfinite(number) or number < 0:
        return 0
    if key == "expire":
        return int(number) if number <= 4102444800 else 0  # <= year 2100
    return int(number) if number <= MAX_TRAFFIC_BYTES else 0


# ---------------------------------------------------------------- storage
_rsa_private = None


def _username_key():
    """RSA-2048 keypair for username encryption; private key beside data."""
    global _rsa_private
    if _rsa_private is not None:
        return _rsa_private
    from cryptography.hazmat.primitives import serialization
    from cryptography.hazmat.primitives.asymmetric import rsa
    key_path = os.path.join(os.path.dirname(os.path.abspath(DATA_FILE)),
                            "username_key.pem")
    if os.path.exists(key_path):
        with open(key_path, "rb") as fh:
            _rsa_private = serialization.load_pem_private_key(fh.read(), None)
    else:
        _rsa_private = rsa.generate_private_key(65537, 2048)
        pem = _rsa_private.private_bytes(
            serialization.Encoding.PEM,
            serialization.PrivateFormat.PKCS8,
            serialization.NoEncryption())
        with open(key_path, "wb") as fh:
            fh.write(pem)
        os.chmod(key_path, 0o600)
    return _rsa_private


def encrypt_username(username):
    from cryptography.hazmat.primitives import hashes
    from cryptography.hazmat.primitives.asymmetric import padding
    cipher = _username_key().public_key().encrypt(
        username.encode(),
        padding.OAEP(mgf=padding.MGF1(hashes.SHA256()),
                     algorithm=hashes.SHA256(), label=None))
    return base64.b64encode(cipher).decode()


def decrypt_username(user):
    enc = user.get("username_enc")
    if not enc:
        return user.get("username", "?")
    try:
        from cryptography.hazmat.primitives import hashes
        from cryptography.hazmat.primitives.asymmetric import padding
        plain = _username_key().decrypt(
            base64.b64decode(enc),
            padding.OAEP(mgf=padding.MGF1(hashes.SHA256()),
                         algorithm=hashes.SHA256(), label=None))
        return plain.decode()
    except Exception:
        return "?"


_url_cipher = None


def _url_key():
    """AES-256 key for subscription URLs, stored beside the data file."""
    global _url_cipher
    if _url_cipher is not None:
        return _url_cipher
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    key_path = os.path.join(os.path.dirname(os.path.abspath(DATA_FILE)),
                            "url_key.bin")
    if os.path.exists(key_path):
        with open(key_path, "rb") as fh:
            key = fh.read()
    else:
        key = AESGCM.generate_key(256)
        with open(key_path, "wb") as fh:
            fh.write(key)
        os.chmod(key_path, 0o600)
    _url_cipher = AESGCM(key)
    return _url_cipher


def encrypt_url(url):
    nonce = os.urandom(12)
    return base64.b64encode(nonce + _url_key().encrypt(nonce, url.encode(), None)).decode()


def decrypt_url(sub):
    enc = sub.get("url_enc")
    if not enc:
        return sub.get("url", "")
    raw = base64.b64decode(enc)
    return _url_key().decrypt(raw[:12], raw[12:], None).decode()


def user_index(data, username):
    """Lookup index for a username; the name itself is never stored plain."""
    return hmac.new(data["secret"].encode(),
                    ("user:" + username.lower()).encode(),
                    hashlib.sha256).hexdigest()


def migrate(data):
    """Convert to multi-user layout; usernames RSA-encrypted (idempotent)."""
    if "users" in data:
        data.setdefault("registration_open", True)
        users = data["users"]
        changed = False
        for record in users.values():
            for sub in record.get("subs", []):
                if sub.get("url"):
                    sub["url_enc"] = encrypt_url(sub.pop("url"))
                    changed = True
                if sub.get("uris") or sub.get("proxies"):
                    changed = True  # save_data encrypts cached nodes
        if changed:
            save_data(data)
        if any(not re.fullmatch(r"[0-9a-f]{64}", key) for key in users):
            converted = {}
            for uname, record in users.items():
                record["username_enc"] = encrypt_username(uname.lower())
                record.pop("username", None)
                converted[user_index(data, uname)] = record
            data["users"] = converted
            save_data(data)
        return data
    admin = {
        "password_hash": data["password_hash"],
        "token": data["token"],
        "prefix": data.get("prefix", True),
        "clean": data.get("clean", True),
        "subs": data.get("subs", []),
        "admin": True,
        "created": int(time.time()),
        "session_ver": 1,
    }
    admin["username_enc"] = encrypt_username(data["username"].lower())
    result = {"secret": data["secret"], "registration_open": True, "users": {}}
    result["users"][user_index(result, data["username"])] = admin
    return result


def _nodes_blob(sub):
    return {k: sub.get(k) for k in ("uris", "proxies", "health")}


def _prune_revoked_sessions(data, now=None):
    """Ensure revoked-session store exists; drop expired/invalid entries."""
    now = time.time() if now is None else now
    revoked = data.get("revoked_sessions")
    if not isinstance(revoked, dict):
        revoked = {}
        data["revoked_sessions"] = revoked
    for key in list(revoked):
        try:
            expiry = float(revoked[key])
        except (TypeError, ValueError):
            del revoked[key]
            continue
        if not math.isfinite(expiry) or expiry <= now:
            del revoked[key]
    return revoked


def _session_token_hash(token):
    return hashlib.sha256(str(token).encode()).hexdigest()


def make_preauth_token(secret):
    """Signed pre-auth CSRF token: <ts>.<nonce>.<hmac> (2h expiry)."""
    ts = str(int(time.time()))
    nonce = secrets.token_hex(16)
    sig = hmac.new(str(secret).encode(), f"preauth.{ts}.{nonce}".encode(),
                   hashlib.sha256).hexdigest()
    return f"{ts}.{nonce}.{sig}"


def verify_preauth_token(secret, token):
    try:
        ts, nonce, sig = str(token).split(".", 2)
        issued = int(ts)
        now = time.time()
        if issued > now + 300 or now - issued > PREAUTH_TTL_SECONDS:
            return False
        if not re.fullmatch(r"[0-9a-f]{32}", nonce):
            return False
        expected = hmac.new(str(secret).encode(),
                            f"preauth.{ts}.{nonce}".encode(),
                            hashlib.sha256).hexdigest()
        return hmac.compare_digest(sig, expected)
    except Exception:
        return False


def load_data():
    with open(DATA_FILE, "r", encoding="utf-8") as f:
        data = migrate(json.load(f))
    _prune_revoked_sessions(data)
    for record in data.get("users", {}).values():
        for sub in record.get("subs", []):
            enc = sub.pop("nodes_enc", None)
            if enc:
                raw = base64.b64decode(enc)
                blob = json.loads(_url_key().decrypt(raw[:12], raw[12:], None))
                sub.update({k: v for k, v in blob.items() if v is not None})
    return data


def save_data(data):
    import copy
    stored = copy.deepcopy(data)
    for record in stored.get("users", {}).values():
        for sub in record.get("subs", []):
            blob = _nodes_blob(sub)
            if any(blob.values()):
                nonce = os.urandom(12)
                cipher = _url_key().encrypt(
                    nonce, json.dumps(blob, ensure_ascii=False).encode(), None)
                sub["nodes_enc"] = base64.b64encode(nonce + cipher).decode()
            for key in ("uris", "proxies", "health"):
                sub.pop(key, None)
    tmp = DATA_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(stored, f, ensure_ascii=False)
    os.chmod(tmp, 0o600)
    os.replace(tmp, DATA_FILE)


CLIENT_PW_ALG = "client-pbkdf2-sha512-v1"
# Browser layer: PBKDF2-HMAC-SHA512, 120k iterations, salt
# "subhub-v1:<lowercase username>", 32-byte hex output. Server layer:
# PBKDF2-HMAC-SHA256 200k over that pre-hash, per-user random salt.
# NOTE: the client pre-hash is password-equivalent if captured
# (pass-the-hash); TLS remains essential. Benefit: plaintext never
# reaches server/proxy/logs, and a DB leak still faces server PBKDF2.
_CLIENT_PREHASH_RE = re.compile(r"[0-9a-f]{64}")


def hash_password(password, salt=None, client=False):
    salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode(), bytes.fromhex(salt), 200_000)
    prefix = "pbkdf2c" if client else "pbkdf2"
    return f"{prefix}$200000${salt}${digest.hex()}"


def is_client_hash(stored):
    return isinstance(stored, str) and stored.startswith("pbkdf2c$")


def valid_client_prehash(value):
    return isinstance(value, str) and bool(_CLIENT_PREHASH_RE.fullmatch(value))


def verify_password(password, stored):
    try:
        _, iters, salt, expected = stored.split("$")
        digest = hashlib.pbkdf2_hmac("sha256", password.encode(),
                                      bytes.fromhex(salt), int(iters))
        return hmac.compare_digest(digest.hex(), expected)
    except Exception:
        return False


_dummy_hash = None


def verify_password_dummy(password):
    """Run a real PBKDF2 verify for nonexistent users (timing equalization)."""
    global _dummy_hash
    if _dummy_hash is None:
        _dummy_hash = hash_password(secrets.token_hex(16))
    return verify_password(password, _dummy_hash)


# ---------------------------------------------------------------- TOTP 2FA
# Optional per-user TOTP (RFC 6238: HMAC-SHA1, 6 digits, 30s step,
# +-1 step window, last accepted counter remembered to block replay).
# Secrets are stored AES-256-GCM encrypted with the existing url_key,
# with a distinct AAD context so ciphertexts cannot be swapped with
# subscription-URL ciphertexts. Recovery codes are high-entropy, so
# salted SHA-256 hashes suffice (single-use, shown once at creation).
_TOTP_AAD = b"subhub-totp-v1"


def totp_new_secret():
    """160-bit random secret, base32 without padding (authenticator form)."""
    return base64.b32encode(secrets.token_bytes(20)).decode().rstrip("=")


def totp_encrypt_secret(secret_b32):
    nonce = os.urandom(12)
    cipher = _url_key().encrypt(nonce, secret_b32.encode(), _TOTP_AAD)
    return base64.b64encode(nonce + cipher).decode()


def totp_decrypt_secret(enc):
    raw = base64.b64decode(enc)
    return _url_key().decrypt(raw[:12], raw[12:], _TOTP_AAD).decode()


def _hotp(secret_bytes, counter):
    digest = hmac.new(secret_bytes, int(counter).to_bytes(8, "big"),
                      hashlib.sha1).digest()
    offset = digest[-1] & 0x0F
    value = (int.from_bytes(digest[offset:offset + 4], "big")
             & 0x7FFFFFFF) % 1_000_000
    return f"{value:06d}"


def totp_verify(secret_b32, code, last_counter=-1, now=None):
    """Return accepted counter, or None. Rejects replayed counters."""
    if not isinstance(code, str):
        return None
    code = code.replace(" ", "").strip()
    if not re.fullmatch(r"[0-9]{6}", code):
        return None
    try:
        padded = secret_b32.upper()
        padded += "=" * ((8 - len(padded) % 8) % 8)
        secret_bytes = base64.b32decode(padded)
    except Exception:
        return None
    now = time.time() if now is None else now
    current = int(now // 30)
    for counter in (current - 1, current, current + 1):
        if counter <= last_counter:
            continue  # replay of an already-accepted code
        if hmac.compare_digest(_hotp(secret_bytes, counter), code):
            return counter
    return None


def totp_otpauth_url(username, secret_b32):
    label = urllib.parse.quote(f"SubHub:{username}", safe="")
    return (f"otpauth://totp/{label}?secret={secret_b32}"
            f"&issuer=SubHub&algorithm=SHA1&digits=6&period=30")


def totp_qr_svg(otpauth_url):
    """Inline QR SVG via vendored segno; empty string if unavailable."""
    try:
        import io
        import segno
        qr = segno.make(otpauth_url, error="m")
        out = io.BytesIO()
        qr.save(out, kind="svg", scale=6, border=2,
                dark="#0f172a", light="#ffffff")
        svg = out.getvalue().decode()
        return svg[svg.index("<svg"):]  # strip XML declaration for inline use
    except Exception:
        return ""


def _recovery_normalize(code):
    return str(code).replace("-", "").replace(" ", "").strip().lower()


def recovery_new_codes(count=8):
    """Return (plain codes to show once, hashed records to store)."""
    plain, records = [], []
    for _ in range(count):
        raw = secrets.token_hex(4)  # 32-bit entropy per code, xxxx-xxxx
        plain.append(f"{raw[:4]}-{raw[4:]}")
        salt = secrets.token_hex(16)
        records.append({
            "salt": salt,
            "hash": hashlib.sha256((salt + raw).encode()).hexdigest(),
            "used": False,
        })
    return plain, records


def recovery_verify(records, code):
    """Mark a matching unused recovery code used; return True if matched."""
    normalized = _recovery_normalize(code)
    if not re.fullmatch(r"[0-9a-f]{8}", normalized):
        return False
    for record in records or []:
        if record.get("used"):
            continue
        digest = hashlib.sha256(
            (str(record.get("salt", "")) + normalized).encode()).hexdigest()
        if hmac.compare_digest(digest, str(record.get("hash", ""))):
            record["used"] = True
            return True
    return False


def user_totp_enabled(user):
    totp = user.get("totp") or {}
    return bool(totp.get("secret_enc"))


def verify_totp_or_recovery(user, code):
    """Verify a 6-digit TOTP or a recovery code against the user record.

    Mutates user record (last_counter / recovery used flag); caller must
    hold _lock and save_data on success. Returns True on success.
    """
    totp = user.get("totp") or {}
    if not totp.get("secret_enc"):
        return False
    try:
        secret = totp_decrypt_secret(totp["secret_enc"])
    except Exception:
        return False
    counter = totp_verify(secret, code, int(totp.get("last_counter", -1)))
    if counter is not None:
        totp["last_counter"] = counter
        user["totp"] = totp
        return True
    if recovery_verify(totp.get("recovery"), code):
        user["totp"] = totp
        return True
    return False


# ---------------------------------------------------------------- daily traffic limit
def _today_cst():
    return time.strftime("%Y-%m-%d", time.gmtime(time.time() + 8 * 3600))


def usage_today(user):
    usage = user.get("usage") or {}
    return int(usage.get("bytes", 0)) if usage.get("date") == _today_cst() else 0


def add_usage(user, amount):
    today = _today_cst()
    usage = user.get("usage") or {}
    if usage.get("date") != today:
        usage = {"date": today, "bytes": 0}
    usage["bytes"] = int(usage.get("bytes", 0)) + int(amount)
    user["usage"] = usage
    return usage["bytes"]


def daily_limit_bytes(data):
    return int(data.get("daily_limit_mb", 100)) * 1024 * 1024


def over_daily_limit(data, user):
    return not user.get("admin") and usage_today(user) >= daily_limit_bytes(data)


# ---------------------------------------------------------------- fetching
def _ip_is_public(ip):
    """True only for globally routable unicast addresses.

    Uses is_global semantics (rejects CGNAT 100.64/10, private, loopback,
    link-local, documentation, benchmarking, ...), plus explicit checks
    for the ranges where is_global is True but the address is still not a
    normal public unicast target (multicast), and for transition/NAT64
    forms that can embed a private IPv4 address.
    """
    try:
        addr = ipaddress.ip_address(ip)
    except ValueError:
        return False
    mapped = getattr(addr, "ipv4_mapped", None)
    if mapped is not None:
        addr = mapped
    if isinstance(addr, ipaddress.IPv6Address):
        if addr in ipaddress.ip_network("64:ff9b::/96") or \
                addr in ipaddress.ip_network("64:ff9b:1::/48"):
            return False  # NAT64 can embed a private IPv4 target
        embedded = getattr(addr, "sixtofour", None)
        if embedded is not None and not _ip_is_public(embedded):
            return False
        teredo = getattr(addr, "teredo", None)
        if teredo is not None and not _ip_is_public(teredo[1]):
            return False
    return bool(addr.is_global) and not (
        addr.is_private or addr.is_loopback or addr.is_link_local
        or addr.is_multicast or addr.is_reserved or addr.is_unspecified)


def _resolve_host(host, port):
    """Resolve once; return [(family, sockaddr)] with ALL IPs validated.

    Raises ValueError if any resolved address is non-public, so a name
    cannot smuggle a private target past the check, and callers connect
    to one of these exact sockaddrs (no second resolution / rebinding).
    """
    try:
        infos = socket.getaddrinfo(host, port, type=socket.SOCK_STREAM)
    except (socket.gaierror, UnicodeError, ValueError):
        raise ValueError("订阅链接域名无法解析")
    seen, resolved = set(), []
    for family, _type, _proto, _canon, sockaddr in infos:
        if sockaddr in seen:
            continue
        seen.add(sockaddr)
        if not ALLOW_PRIVATE and not _ip_is_public(sockaddr[0]):
            raise ValueError("订阅链接指向内网地址，已拒绝")
        resolved.append((family, sockaddr))
    if not resolved:
        raise ValueError("订阅链接域名无法解析")
    return resolved


def _host_is_public(host):
    if ALLOW_PRIVATE:
        return True
    try:
        return bool(_resolve_host(host, 443))
    except ValueError:
        return False


class _PinnedConnection(http.client.HTTPConnection):
    """HTTP(S) connection to a pre-validated IP.

    The original hostname is kept for the Host header and, for HTTPS,
    as the TLS SNI / certificate hostname, so pinning does not weaken
    certificate verification.
    """

    def __init__(self, host, port, family, sockaddr, use_tls, timeout=20):
        # http.client brackets IPv6 hosts in the Host header itself.
        super().__init__(host, port, timeout=timeout)
        self._family = family
        self._sockaddr = sockaddr
        self._use_tls = use_tls
        self._tls_hostname = host
        if use_tls:
            self.default_port = 443

    def connect(self):
        sock = socket.socket(self._family, socket.SOCK_STREAM)
        try:
            sock.settimeout(self.timeout)
            sock.connect(self._sockaddr)
            if self._use_tls:
                context = ssl.create_default_context()
                sock = context.wrap_socket(sock, server_hostname=self._tls_hostname)
        except Exception:
            sock.close()
            raise
        self.sock = sock


def fetch_url(url, user_agent):
    """Fetch with manual redirects + SSRF guard. Returns (text, headers).

    Each hop is resolved once, every resolved IP must be public, and the
    TCP connection goes to a validated IP (Host/SNI keep the hostname),
    which closes the DNS-rebinding TOCTOU window.
    """
    current = url
    for _hop in range(6):  # initial request + up to 5 redirects
        parsed = urllib.parse.urlparse(current)
        if parsed.scheme not in ("http", "https") or not parsed.hostname:
            raise ValueError("订阅链接必须是 http/https 地址")
        try:
            port = parsed.port
        except ValueError:
            raise ValueError("订阅链接端口不合法")
        use_tls = parsed.scheme == "https"
        port = port or (443 if use_tls else 80)
        if _valid_port(port) is None:
            raise ValueError("订阅链接端口不合法")
        host = parsed.hostname
        try:
            ipaddress.ip_address(host)
            ascii_host = host  # IP literal (incl. IPv6 without brackets)
        except ValueError:
            try:
                ascii_host = host.encode("idna").decode("ascii")
            except (UnicodeError, ValueError):
                raise ValueError("订阅链接域名不合法")
        resolved = _resolve_host(ascii_host, port)
        target = parsed.path or "/"
        if parsed.query:
            target += "?" + parsed.query
        headers = {"User-Agent": user_agent, "Accept": "*/*"}
        if parsed.username:
            cred = urllib.parse.unquote(parsed.username)
            if parsed.password:
                cred += ":" + urllib.parse.unquote(parsed.password)
            headers["Authorization"] = "Basic " + base64.b64encode(
                cred.encode()).decode()
        last_error = None
        for family, sockaddr in resolved:
            conn = _PinnedConnection(ascii_host, port, family, sockaddr,
                                     use_tls, timeout=20)
            try:
                conn.request("GET", target, headers=headers)
                resp = conn.getresponse()
                status = resp.status
                resp_headers = dict(resp.getheaders())
                if status in (301, 302, 303, 307, 308):
                    location = resp_headers.get("Location") or resp_headers.get("location")
                    resp.read(MAX_FETCH_BYTES + 1)
                    if not location:
                        raise ValueError(f"上游返回 HTTP {status} 且无跳转地址")
                    current = urllib.parse.urljoin(current, location)
                    break
                if status >= 400:
                    raise ValueError(f"上游返回 HTTP {status}")
                body = resp.read(MAX_FETCH_BYTES + 1)
                if len(body) > MAX_FETCH_BYTES:
                    raise ValueError("订阅内容过大")
                return body.decode("utf-8", "replace"), resp_headers
            except ValueError:
                raise
            except Exception as e:  # connect/TLS/read failure: try next IP
                last_error = e
                continue
            finally:
                conn.close()
        else:
            raise ValueError(f"连接订阅服务器失败：{last_error}")
        continue  # redirect: re-validate the next hop from scratch
    raise ValueError("跳转次数过多")


def _b64decode_loose(text):
    text = re.sub(r"\s+", "", text.strip())
    text += "=" * (-len(text) % 4)
    return base64.urlsafe_b64decode(text).decode("utf-8", "replace")


def parse_uris(text):
    lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
    uris = [ln for ln in lines if ln.lower().startswith(URI_SCHEMES)]
    if uris:
        return uris
    try:
        decoded = _b64decode_loose(text)
    except Exception:
        return []
    return [ln.strip() for ln in decoded.splitlines()
            if ln.strip().lower().startswith(URI_SCHEMES)]


def parse_clash_proxies(text):
    if yaml is None or not isinstance(text, str) or "proxies" not in text:
        return []
    try:
        doc = yaml.safe_load(text)
    except Exception:
        return []
    if not isinstance(doc, dict):
        return []
    proxies = doc.get("proxies") or []
    if not isinstance(proxies, list):
        return []
    cleaned = []
    for entry in proxies[:10000]:
        try:
            if not isinstance(entry, dict):
                continue
            name, ptype = entry.get("name"), entry.get("type")
            if not isinstance(name, str) or not name.strip():
                continue
            if not isinstance(ptype, str) or not ptype.strip():
                continue
            proxy = dict(entry)
            if "server" in proxy and proxy["server"] is not None:
                if not isinstance(proxy["server"], str) or not proxy["server"].strip():
                    continue
                proxy["server"] = proxy["server"].strip()
            if "port" in proxy and proxy["port"] is not None:
                port = _valid_port(proxy["port"])
                if port is None:
                    continue
                proxy["port"] = port
            cleaned.append(proxy)
        except Exception:
            continue  # one malformed proxy must not kill the refresh
    return cleaned


def parse_traffic(headers):
    raw = ""
    try:
        items = headers.items() if isinstance(headers, dict) else []
        for key, value in items:
            if str(key).lower() == "subscription-userinfo":
                raw = str(value)
                break
    except Exception:
        return {}
    traffic = {}
    for part in raw.split(";"):
        try:
            if "=" not in part:
                continue
            k, v = part.strip().split("=", 1)
            k = k.strip()
            if not k:
                continue
            number = float(v.strip())
            if not math.isfinite(number) or number < 0:
                continue
            if k == "expire":
                if number > 4102444800:  # beyond year 2100: absurd
                    continue
            elif number > MAX_TRAFFIC_BYTES:
                continue
            traffic[k] = int(number)
        except (ValueError, OverflowError):
            continue
    return traffic


def refresh_sub(sub, clean=True):
    """Fetch one subscription in both flavours; update sub in place.

    Network I/O: callers must NOT hold _lock while calling this.
    """
    uris, proxies, traffic, errors = [], [], {}, []
    fetched = 0
    for ua in ("v2rayN/6.60", "clash-verge/v2.0.0"):
        try:
            text, headers = fetch_url(decrypt_url(sub), ua)
            fetched += len(text.encode())
        except Exception as e:
            errors.append(str(e))
            continue
        try:
            traffic = parse_traffic(headers) or traffic
        except Exception:
            pass
        try:
            found_uris = parse_uris(text)
        except Exception:
            found_uris = []
        try:
            found_proxies = parse_clash_proxies(text)
        except Exception:
            found_proxies = []
        for u in found_uris[:10000]:
            try:
                if isinstance(u, str) and u not in uris:
                    uris.append(u)
            except Exception:
                continue
        seen = {(p.get("name"), p.get("server"), p.get("port")) for p in proxies}
        for p in found_proxies:
            try:
                key = (p.get("name"), p.get("server"), p.get("port"))
                if key not in seen:
                    proxies.append(p)
                    seen.add(key)
            except Exception:
                continue
        if uris and proxies:
            break
    sub["_fetched_bytes"] = fetched
    sub["updated"] = int(time.time())
    if uris or proxies:
        sub["uris"] = uris
        sub["proxies"] = proxies
        sub["traffic"] = traffic
        sub["error"] = ""
        if clean:
            try:
                check_sub_health(sub)
            except Exception:
                pass  # health probing must never fail a refresh
    else:
        sub["error"] = errors[0] if errors else "未解析到任何节点（链接可能已失效或格式不支持）"
    return sub


def _claim_refresh(sub_id):
    with _refreshing_lock:
        if sub_id in _refreshing:
            return False
        _refreshing.add(sub_id)
        return True


def _release_refresh(sub_id):
    with _refreshing_lock:
        _refreshing.discard(sub_id)


_REFRESH_RESULT_FIELDS = ("uris", "proxies", "traffic", "error", "updated",
                          "health", "health_checked")


def _merge_refresh_result(target, worked):
    """Copy refresh/health results into the live record, preserving any
    concurrent edits to other fields (enabled/shared/name/...)."""
    for field in _REFRESH_RESULT_FIELDS:
        if field in worked:
            target[field] = worked[field]


def refresh_all(user, only_id=None):
    """Refresh a (snapshot) user's subs. Network I/O: no _lock held."""
    for sub in user["subs"]:
        if only_id and sub["id"] != only_id:
            continue
        if not _claim_refresh(sub["id"]):
            continue
        try:
            refresh_sub(sub, user.get("clean", True))
        finally:
            _release_refresh(sub["id"])


def maybe_auto_refresh():
    """Refresh stale subs: snapshot under lock, fetch outside, merge back."""
    now = time.time()
    jobs = []  # (user_index, sub_id, snapshot_sub, clean)
    with _lock:
        data = load_data()
        for index, user in data["users"].items():
            for sub in user["subs"]:
                if not sub.get("enabled", True):
                    continue
                if now - sub.get("updated", 0) <= STALE_SECONDS:
                    continue
                if not _claim_refresh(sub["id"]):
                    continue
                jobs.append((index, sub["id"], copy.deepcopy(sub),
                             user.get("clean", True)))
    if not jobs:
        return
    try:
        for _index, _sid, snapshot, clean in jobs:
            try:
                refresh_sub(snapshot, clean)  # network, outside _lock
            except Exception:
                snapshot.setdefault("error", "刷新失败")
        with _lock:
            data = load_data()
            changed = False
            for index, sid, snapshot, _clean in jobs:
                user = data["users"].get(index)
                if not user:
                    continue  # user deleted while fetching
                target = next((s for s in user["subs"] if s["id"] == sid), None)
                if target is None:
                    continue  # sub deleted while fetching
                _merge_refresh_result(target, snapshot)
                add_usage(user, snapshot.pop("_fetched_bytes", 0))
                changed = True
            if changed:
                save_data(data)
    finally:
        for _index, sid, _snapshot, _clean in jobs:
            _release_refresh(sid)


# ---------------------------------------------------------------- node naming / conversion
def uri_name(uri):
    if uri.lower().startswith("vmess://"):
        try:
            obj = json.loads(_b64decode_loose(uri[8:]))
            return obj.get("ps") or "vmess"
        except Exception:
            return "vmess"
    frag = urllib.parse.urlparse(uri).fragment
    return urllib.parse.unquote(frag) if frag else uri.split("://")[0]


def rename_uri(uri, new_name):
    if uri.lower().startswith("vmess://"):
        try:
            obj = json.loads(_b64decode_loose(uri[8:]))
            obj["ps"] = new_name
            encoded = base64.b64encode(
                json.dumps(obj, ensure_ascii=False).encode()).decode()
            return "vmess://" + encoded
        except Exception:
            return uri
    base = uri.split("#", 1)[0]
    return base + "#" + urllib.parse.quote(new_name, safe="")


def _split_host_port(authority):
    authority = str(authority).rsplit("@", 1)[-1]
    if authority.startswith("["):
        host, _, rest = authority[1:].partition("]")
        port = _valid_port(rest.lstrip(":") or "443")
    else:
        host, _, raw_port = authority.rpartition(":")
        if not host:  # no colon at all: whole thing is the host
            host, raw_port = authority, ""
        port = _valid_port(raw_port or "443")
    if not host or port is None:
        raise ValueError("bad host:port")
    return host, port



INFO_NODE_RE = re.compile(
    r"剩余|已用|到期|过期|重置|套餐|官网|官方|客服|公告|通知|邀请|充值|续费|工单|"
    r"流量[:：]|订阅[:：]|邮箱|QQ群|telegram|t\.me|https?://|expire|traffic|official",
    re.IGNORECASE)
UDP_SCHEMES = ("hysteria2", "hy2", "tuic")


def is_info_node(name):
    return bool(INFO_NODE_RE.search(str(name or "")))


def uri_endpoint(uri):
    """Return (host, port) for a node URI, or None."""
    try:
        if not isinstance(uri, str):
            return None
        scheme = uri.split("://", 1)[0].lower()
        if scheme == "vmess":
            obj = json.loads(_b64decode_loose(uri[8:]))
            host, port = obj.get("add"), _valid_port(obj.get("port"))
            if isinstance(host, str) and host.strip() and port is not None:
                return host.strip(), port
            return None
        parsed = urllib.parse.urlparse(uri)
        try:
            parsed_port = parsed.port
        except ValueError:
            return None
        if parsed.hostname and parsed_port:
            port = _valid_port(parsed_port)
            return (parsed.hostname, port) if port is not None else None
        if scheme == "ss":
            decoded = _b64decode_loose(uri[5:].split("#")[0].split("?")[0])
            _, _, authority = decoded.rpartition("@")
            return _split_host_port(authority)
    except Exception:
        return None
    return None


def _tcp_check(host, port):
    """TCP-connect one parsed-subscription endpoint (pinned resolved IP)."""
    try:
        port = _valid_port(port)
        if not isinstance(host, str) or not host.strip() or port is None:
            return {"ok": False, "ms": None}
        if not _probe_port_allowed(port):
            return {"ok": False, "ms": None}
        infos = socket.getaddrinfo(host.strip(), port, proto=socket.IPPROTO_TCP)
        if not infos:
            return {"ok": False, "ms": None}
        family, _type, _proto, _canon, sockaddr = infos[0]
        ip = sockaddr[0]
        if not ALLOW_PRIVATE and not _ip_is_public(ip):
            return {"ok": False, "ms": None}
        start = time.time()
        with socket.socket(family, socket.SOCK_STREAM) as sock:
            sock.settimeout(3)
            sock.connect(sockaddr)  # exact resolved IP: no re-resolution
            return {"ok": True, "ms": int((time.time() - start) * 1000), "ip": ip}
    except Exception:
        return {"ok": False, "ms": None}


def check_sub_health(sub):
    """TCP-connect unique node endpoints (capped); store sub['health'].

    Network I/O: callers must NOT hold _lock. Endpoints come only from
    the parsed subscription; at most MAX_PROBE_ENDPOINTS are probed and
    only ports 80/443/8443 or >=1024.
    """
    endpoints = {}
    try:
        uris = sub.get("uris", []) or []
    except Exception:
        uris = []
    for uri in uris:
        try:
            if not isinstance(uri, str):
                continue
            scheme = uri.split("://", 1)[0].lower()
            if scheme in UDP_SCHEMES:
                continue
            ep = uri_endpoint(uri)
            if ep and _probe_port_allowed(ep[1]):
                endpoints[f"{ep[0]}:{ep[1]}"] = ep
        except Exception:
            continue
    try:
        proxies = sub.get("proxies", []) or []
    except Exception:
        proxies = []
    for proxy in proxies:
        try:
            if not isinstance(proxy, dict):
                continue
            if str(proxy.get("type", "")).lower() in UDP_SCHEMES:
                continue
            server, port = proxy.get("server"), _valid_port(proxy.get("port"))
            if isinstance(server, str) and server.strip() and port is not None \
                    and _probe_port_allowed(port):
                endpoints[f"{server.strip()}:{port}"] = (server.strip(), port)
        except Exception:
            continue
    capped = dict(list(endpoints.items())[:MAX_PROBE_ENDPOINTS])
    health = {}
    if capped:
        with concurrent.futures.ThreadPoolExecutor(max_workers=32) as pool:
            futures = {pool.submit(_tcp_check, host, port): key
                       for key, (host, port) in capped.items()}
            for future in concurrent.futures.as_completed(futures):
                try:
                    health[futures[future]] = future.result()
                except Exception:
                    health[futures[future]] = {"ok": False, "ms": None}
    sub["health"] = health
    sub["health_checked"] = int(time.time())
    return health


def _endpoint_dead(health, host, port):
    entry = (health or {}).get(f"{host}:{port}")
    return bool(entry) and not entry.get("ok")


def uri_to_clash(uri):
    """Best-effort conversion of common URI schemes to a Clash proxy dict."""
    try:
        scheme = uri.split("://", 1)[0].lower()
        name = uri_name(uri)
        if scheme == "vmess":
            obj = json.loads(_b64decode_loose(uri[8:]))
            proxy = {"name": name, "type": "vmess", "server": obj["add"],
                     "port": int(obj["port"]), "uuid": obj["id"],
                     "alterId": int(obj.get("aid") or 0),
                     "cipher": obj.get("scy") or "auto", "udp": True}
            if obj.get("tls") == "tls":
                proxy["tls"] = True
                if obj.get("sni"):
                    proxy["servername"] = obj["sni"]
            net = obj.get("net") or "tcp"
            if net == "ws":
                proxy["network"] = "ws"
                proxy["ws-opts"] = {"path": obj.get("path") or "/",
                                    "headers": {"Host": obj.get("host") or obj["add"]}}
            elif net == "grpc":
                proxy["network"] = "grpc"
                proxy["grpc-opts"] = {"grpc-service-name": obj.get("path") or ""}
            return proxy
        parsed = urllib.parse.urlparse(uri)
        query = dict(urllib.parse.parse_qsl(parsed.query))
        host, port = _split_host_port(parsed.netloc)
        userinfo = urllib.parse.unquote(parsed.netloc.rsplit("@", 1)[0]) \
            if "@" in parsed.netloc else ""
        if scheme == "ss":
            if userinfo and ":" not in userinfo:
                userinfo = _b64decode_loose(userinfo)
            elif not userinfo:
                decoded = _b64decode_loose(uri[5:].split("#")[0].split("?")[0])
                cred, _, authority = decoded.rpartition("@")
                userinfo = cred
                host, port = _split_host_port(authority)
            method, _, password = userinfo.partition(":")
            if query.get("plugin"):
                return None
            return {"name": name, "type": "ss", "server": host, "port": port,
                    "cipher": method, "password": password, "udp": True}
        if scheme == "trojan":
            proxy = {"name": name, "type": "trojan", "server": host, "port": port,
                     "password": userinfo, "udp": True}
            if query.get("sni") or query.get("peer"):
                proxy["sni"] = query.get("sni") or query.get("peer")
            if query.get("allowInsecure") in ("1", "true"):
                proxy["skip-cert-verify"] = True
            return proxy
        if scheme == "vless":
            proxy = {"name": name, "type": "vless", "server": host, "port": port,
                     "uuid": userinfo, "udp": True}
            if query.get("flow"):
                proxy["flow"] = query["flow"]
            security = query.get("security", "")
            if security in ("tls", "reality"):
                proxy["tls"] = True
                if query.get("sni"):
                    proxy["servername"] = query["sni"]
                if query.get("fp"):
                    proxy["client-fingerprint"] = query["fp"]
                if security == "reality":
                    proxy["reality-opts"] = {
                        "public-key": query.get("pbk", ""),
                        "short-id": query.get("sid", "")}
            net = query.get("type", "tcp")
            if net == "ws":
                proxy["network"] = "ws"
                proxy["ws-opts"] = {"path": query.get("path", "/"),
                                    "headers": {"Host": query.get("host", host)}}
            elif net == "grpc":
                proxy["network"] = "grpc"
                proxy["grpc-opts"] = {"grpc-service-name": query.get("serviceName", "")}
            return proxy
        if scheme in ("hysteria2", "hy2"):
            proxy = {"name": name, "type": "hysteria2", "server": host,
                     "port": port, "password": userinfo}
            if query.get("sni"):
                proxy["sni"] = query["sni"]
            if query.get("insecure") in ("1", "true"):
                proxy["skip-cert-verify"] = True
            if query.get("obfs"):
                proxy["obfs"] = query["obfs"]
                proxy["obfs-password"] = query.get("obfs-password", "")
            return proxy
    except Exception:
        return None
    return None


_geo_cache = {}
_ip2region_searcher = None


def _local_ip_lookup(ip):
    """Offline ip2region lookup: country|province|city|ISP|code or None."""
    global _ip2region_searcher
    try:
        if _ip2region_searcher is None:
            import sys
            sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
            from ip2region import searcher, util
            db_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                   "ip2region_v4.xdb")
            with open(db_path, "rb") as fh:
                _ip2region_searcher = searcher.new_with_buffer(util.IPv4, fh.read())
        return _ip2region_searcher.search(ip)
    except Exception:
        return None


def ip_region(ip):
    """Classify pull IP via local ip2region: south/north/west/None."""
    if not ip or ":" in ip:
        return None
    cached = _geo_cache.get(ip)
    if cached and time.time() - cached[0] < 3600:
        return cached[1]
    region = None
    result = _local_ip_lookup(ip)
    if result:
        parts = result.split("|")
        if len(parts) >= 5 and parts[4] == "CN":
            province = parts[1]
            if any(k in province for k in ("广东", "广西", "海南", "福建", "湖南",
                                            "江西", "云南", "贵州", "四川", "重庆")):
                region = "south"
            elif any(k in province for k in ("新疆", "西藏", "甘肃", "青海", "宁夏")):
                region = "west"
            elif province and province != "0":
                region = "north"
    _geo_cache[ip] = (time.time(), region)
    return region


_REGION_PREFER = {
    "south": ("香港", "台湾", "新加坡", "马来西亚", "HK", "TW", "SG"),
    "north": ("日本", "韩国", "香港", "台湾", "JP", "KR", "HK"),
    "west": ("香港", "新加坡", "日本", "美国", "HK", "SG", "US"),
}


def region_factor(region, name):
    if not region:
        return 1.0
    return 0.5 if any(k in name for k in _REGION_PREFER.get(region, ())) else 1.5


_CF_NETWORKS = [ipaddress.ip_network(c) for c in (
    "173.245.48.0/20", "103.21.244.0/22", "103.22.200.0/22", "103.31.4.0/22",
    "141.101.64.0/18", "108.162.192.0/18", "190.93.240.0/20", "188.114.96.0/20",
    "197.234.240.0/22", "198.41.128.0/17", "162.158.0.0/15", "104.16.0.0/13",
    "104.24.0.0/14", "172.64.0.0/13", "131.0.72.0/22")]


def is_cdn_entry(entry, name=""):
    if "cdn" in str(name).lower():
        return True
    ip = (entry or {}).get("ip")
    if not ip:
        return False
    try:
        addr = ipaddress.ip_address(ip)
    except ValueError:
        return False
    return any(addr in net for net in _CF_NETWORKS)


def merged_nodes(user, shared_subs=(), region=None):
    """Return (uris, clash_proxies, traffic, removed) merged across enabled subs.

    When clean mode is on, info nodes, duplicates and TCP-unreachable nodes
    are excluded from the merged output (they stay in the cache and return
    automatically once reachable again).
    """
    prefix = user.get("prefix", True)
    clean = user.get("clean", True)
    uris, proxies, seen_uri, seen_proxy = [], [], set(), set()
    removed = 0
    traffic = {"upload": 0, "download": 0, "total": 0, "expire": 0}
    combined = [(sub, True) for sub in shared_subs] + [(sub, False) for sub in user["subs"]]
    for sub, is_shared in combined:
        if not sub.get("enabled", True):
            continue
        tag = f"[{sub['name']}] " if prefix else ""
        health = sub.get("health") or {}
        for uri in sub.get("uris", []):
            name = uri_name(uri)
            scheme = uri.split("://", 1)[0].lower()
            ep = uri_endpoint(uri)
            dedupe_key = hashlib.sha1(uri.split("#")[0].encode()).hexdigest()
            if clean and is_info_node(name):
                removed += 1
                continue
            if dedupe_key in seen_uri or uri in seen_uri:
                if clean:
                    removed += 1
                continue
            if clean and ep and scheme not in UDP_SCHEMES and _endpoint_dead(health, ep[0], ep[1]):
                removed += 1
                continue
            seen_uri.add(dedupe_key)
            seen_uri.add(uri)
            entry = health.get(f"{ep[0]}:{ep[1]}") if ep else None
            latency = entry.get("ms") if entry and entry.get("ok") else None
            if latency is not None and is_cdn_entry(entry, name):
                latency = latency + 100000  # main group: non-CDN first
            
            uris.append((latency, rename_uri(uri, tag + name) if tag else uri))
        sub_proxies = list(sub.get("proxies", []))
        if not sub_proxies:  # convert from URIs when upstream gave no YAML
            for uri in sub.get("uris", []):
                converted = uri_to_clash(uri)
                if converted:
                    sub_proxies.append(converted)
        for proxy in sub_proxies:
            ptype = str(proxy.get("type", "")).lower()
            if clean and is_info_node(proxy.get("name", "")):
                continue
            dedupe_key = hashlib.sha1(json.dumps(
                {k: v for k, v in proxy.items() if k != "name"},
                sort_keys=True, default=str).encode()).hexdigest()
            if dedupe_key in seen_proxy:
                continue
            if (clean and ptype not in UDP_SCHEMES and proxy.get("server")
                    and _endpoint_dead(health, proxy["server"], proxy.get("port"))):
                continue
            seen_proxy.add(dedupe_key)
            item = dict(proxy)
            item["name"] = tag + str(item.get("name", "node"))
            entry = health.get(f"{proxy.get('server')}:{proxy.get('port')}")
            latency = entry.get("ms") if entry and entry.get("ok") else None
            if latency is not None and is_cdn_entry(entry, item["name"]):
                latency = latency + 100000  # main group: non-CDN first
            
            proxies.append((latency, item))
        if is_shared:
            continue  # shared nodes don't count toward the viewer's traffic info
        for key in traffic:
            value = _safe_traffic_value(
                key, (sub.get("traffic") or {}).get(key, 0))
            if key == "expire":
                traffic[key] = max(traffic[key], value)
            else:
                traffic[key] += value
    # fastest-N filter: sort by measured TCP latency, keep the quickest
    fastest = int(user.get("fastest", 0) or 0)
    if fastest > 0:
        # main group: raw measured latency only, nothing else
        uris.sort(key=lambda item: item[0] if item[0] is not None else 10 ** 9)
        proxies.sort(key=lambda item: item[0] if item[0] is not None else 10 ** 9)
        removed += max(0, len(uris) - fastest)
        uris = uris[:fastest]
        proxies = proxies[:fastest]
    if fastest <= 0:
        uris.sort(key=lambda item: item[0] if item[0] is not None else 10 ** 9)
        proxies.sort(key=lambda item: item[0] if item[0] is not None else 10 ** 9)
    uris = [uri for _latency, uri in uris]
    proxies = [proxy for _latency, proxy in proxies]
    # de-duplicate clash names
    counts = {}
    for proxy in proxies:
        base = proxy["name"]
        counts[base] = counts.get(base, 0) + 1
        if counts[base] > 1:
            proxy["name"] = f"{base} #{counts[base]}"
    return uris, proxies, traffic, removed


def shared_subscriptions(data, viewer, respect_opt=True):
    """Subscriptions other users opted to share with everyone."""
    if respect_opt and not viewer.get("use_shared", False):
        return []
    shared = []
    for uname, candidate in data["users"].items():
        if candidate is viewer:
            continue
        for sub in candidate["subs"]:
            if sub.get("shared", bool(candidate.get("admin"))):
                item = dict(sub)
                item["_owner"] = decrypt_username(candidate)
                shared.append(item)
    return shared


# ---------------------------------------------------------------- web UI
PAGE_CSS = """
*{box-sizing:border-box}body{margin:0;font-family:-apple-system,'PingFang SC','Microsoft YaHei',sans-serif;
background:linear-gradient(160deg,#0f172a,#1e293b 55%,#0c4a6e);color:#e2e8f0;min-height:100vh}
.wrap{max-width:860px;margin:0 auto;padding:28px 16px 60px}
h1{font-size:26px;margin:0 0 4px}.sub{color:#94a3b8;font-size:14px;margin-bottom:22px}
.card{background:rgba(255,255,255,.06);border:1px solid rgba(255,255,255,.12);
border-radius:16px;padding:18px;margin-bottom:16px;backdrop-filter:blur(6px)}
.card h2{font-size:17px;margin:0 0 12px}
input[type=text],input[type=url],input[type=password],textarea{width:100%;padding:11px 12px;margin:6px 0;
border-radius:10px;border:1px solid rgba(255,255,255,.2);background:rgba(0,0,0,.25);color:#f1f5f9;font-size:15px;
font-family:inherit;box-sizing:border-box}
.announce{border-color:rgba(56,189,248,.45);background:rgba(14,116,144,.22)}
.announce .body{line-height:1.8;font-size:15px;word-break:break-word}
button,.btn{background:#0ea5e9;color:#fff;border:0;border-radius:10px;padding:10px 18px;
font-size:15px;cursor:pointer;display:inline-block;text-decoration:none}
button:hover,.btn:hover{background:#0284c7}
button.ghost{background:rgba(255,255,255,.1)}button.danger{background:#dc2626}
button.small{padding:6px 12px;font-size:13px;border-radius:8px}
.stats{display:flex;gap:12px;flex-wrap:wrap}.stat{flex:1;min-width:140px;text-align:center;
background:rgba(255,255,255,.06);border:1px solid rgba(255,255,255,.12);border-radius:16px;padding:16px}
.stat b{font-size:28px;display:block}.stat span{color:#94a3b8;font-size:13px}
.linkrow{display:flex;gap:8px;margin:8px 0}.linkrow input{flex:1;margin:0;font-size:13px}
.meta{color:#94a3b8;font-size:13px;line-height:1.7}.err{color:#fca5a5}
.ok{color:#86efac}.badge{background:#164e63;color:#a5f3fc;border-radius:999px;
padding:2px 10px;font-size:12px;margin-left:8px}.badge.off{background:#3f3f46;color:#d4d4d8}
.bar{height:8px;background:rgba(255,255,255,.12);border-radius:99px;overflow:hidden;margin:6px 0}
.bar i{display:block;height:100%;background:#38bdf8}
.row{display:flex;gap:8px;flex-wrap:wrap;align-items:center;margin-top:10px}
.login{max-width:380px;margin:12vh auto 0}
label{font-size:14px;color:#cbd5e1}
"""

FAVICON_SVG = """<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 64 64">
<rect width="64" height="64" rx="14" fill="#0f172a"/>
<g fill="none" stroke="#38bdf8" stroke-width="5" stroke-linecap="round">
<path d="M26 38a10 10 0 0 0 14 0l6-6a10 10 0 1 0-14-14l-3 3"/>
<path d="M38 26a10 10 0 0 0-14 0l-6 6a10 10 0 1 0 14 14l3-3"/>
</g>
<circle cx="32" cy="32" r="3.5" fill="#e0f2fe"/>
</svg>"""

_PW_JS_BODY = "const SUBHUB_PW_ALG='client-pbkdf2-sha512-v1';" \
    "const SUBHUB_WEAK=new Set(" + json.dumps(sorted(_WEAK_PASSWORDS)) + ");" + r"""
async function subhubPrehash(username, password) {
  if (!window.crypto || !crypto.subtle) throw new Error('no-webcrypto');
  const enc = new TextEncoder();
  const key = await crypto.subtle.importKey('raw', enc.encode(password),
    'PBKDF2', false, ['deriveBits']);
  const bits = await crypto.subtle.deriveBits(
    {name: 'PBKDF2', salt: enc.encode('subhub-v1:' + username.toLowerCase()),
     iterations: 120000, hash: 'SHA-512'}, key, 256);
  return [...new Uint8Array(bits)].map(b => b.toString(16).padStart(2, '0')).join('');
}
function subhubWeak(pw, username) {
  const low = pw.toLowerCase();
  if (SUBHUB_WEAK.has(low)) return true;
  if (username && low === username.toLowerCase()) return true;
  if (new Set(pw).size === 1) return true;
  if (/^\d{6,}$/.test(pw)) {
    let up = true, down = true;
    for (let i = 1; i < pw.length; i++) {
      const d = pw.charCodeAt(i) - pw.charCodeAt(i - 1);
      if (d !== 1) up = false;
      if (d !== -1) down = false;
    }
    if (up || down) return true;
  }
  return false;
}
function subhubPwErr(form, msg) {
  let e = form.querySelector('.pw-err');
  if (!e) { e = document.createElement('div'); e.className = 'err pw-err';
    e.style.margin = '8px 0'; form.appendChild(e); }
  e.textContent = msg;
}
/* pwfx: weak/wrong password dots thrown out; correct dots fuse into a smooth polyline check */
function pwfxAttach(input, opts) {
  opts = opts || {};
  if (!input || input.dataset.pwfx) return null;
  input.dataset.pwfx = '1';
  var wrap = document.createElement('div');
  wrap.style.cssText = 'position:relative;margin-bottom:32px';
  input.parentNode.insertBefore(wrap, input);
  wrap.appendChild(input);
  var cv = document.createElement('canvas');
  cv.style.cssText = 'position:absolute;left:0;top:0;width:100%;height:calc(100% + 48px);pointer-events:none;z-index:1';
  wrap.appendChild(cv);
  input.style.color = 'transparent';
  input.style.caretColor = 'transparent';
  input.style.position = 'relative';
  input.style.zIndex = '2';
  input.style.background = 'transparent';
  input.style.borderColor = 'transparent';
  input.style.boxShadow = 'none';
  input.style.outline = 'none';
  var focused = false;
  input.addEventListener('focus', function () { focused = true; });
  input.addEventListener('blur', function () { focused = false; });
  var sag = 0, target = 0, color = '#ff5a5a', hide = false, dead = false, forceGreen = false;
  var interacted = false, manual = false;
  ['keydown','beforeinput','paste'].forEach(function (ev) {
    input.addEventListener(ev, function () { manual = true; });
  });
  input.addEventListener('input', function () { if (manual) interacted = true; });
  // Browsers may autofill late (e.g. on focus); keep clearing until real typing.
  var guard = setInterval(function () {
    if (interacted) { clearInterval(guard); return; }
    if (input.value) input.value = '';
  }, 200);
  setTimeout(function () { clearInterval(guard); }, 30000);
  function score(s) {
    var v = 0;
    if (s.length >= 8) v++;
    if (s.length >= 14) v++;
    if (/[a-z]/.test(s) && /[A-Z]/.test(s)) v++;
    if (/\d/.test(s)) v++;
    if (/[^A-Za-z0-9]/.test(s)) v++;
    if (/123456|password|qwerty|111111|abc123/i.test(s)) v = 0;
    if (opts.weak && opts.weak(s)) v = 0;
    return v;
  }
  function spacingFor(width, padL, len) {
    return Math.min(15, (width - padL - 14) / Math.max(1, len));
  }
  function draw() {
    if (dead) return;
    var r = cv.getBoundingClientRect();
    if (r.width > 0) {
      var dpr = window.devicePixelRatio || 1;
      cv.width = r.width * dpr; cv.height = r.height * dpr;
      var c = cv.getContext('2d'); c.scale(dpr, dpr);
      var v = score(input.value);
      target = forceGreen ? 0 : ((interacted && input.value) ? Math.max(0.04, 1 - v / 4) : 0);
      color = (forceGreen || v >= 3) ? '#39e75f' : '#ff5a5a';
      sag += (target - sag) * ((interacted && input.value) ? 0.1 : 0.45);
      if ((!interacted || !input.value) && sag < 0.01) sag = 0;
      var oy = input.offsetTop;
      var baseY = oy + input.offsetHeight - 2;
      c.clearRect(0, 0, r.width, r.height);
      // bent password box: bottom edge sags with the line
      var bw = r.width - 1, bh = oy + input.offsetHeight - 1, br = 10;
      c.beginPath();
      c.moveTo(br, oy + 0.5);
      c.lineTo(bw - br, oy + 0.5); c.arcTo(bw, oy + 0.5, bw, oy + br, br);
      c.lineTo(bw, bh - br);
      c.quadraticCurveTo(bw, bh, bw - br, bh);
      c.quadraticCurveTo(bw / 2, bh + sag * 40, br, bh);
      c.quadraticCurveTo(0.5, bh, 0.5, bh - br);
      c.lineTo(0.5, oy + br); c.arcTo(0.5, oy + 0.5, br, oy + 0.5, br);
      c.closePath();
      c.fillStyle = opts.bg || 'rgba(0,0,0,.25)'; c.fill();
      c.strokeStyle = focused ? (opts.focusBorder || 'rgba(180,200,255,.9)')
                              : (opts.border || 'rgba(255,255,255,.35)');
      c.lineWidth = focused ? 2 : 1; c.stroke();
      if (interacted && input.value) {
        c.strokeStyle = color; c.lineWidth = 2; c.beginPath();
        c.moveTo(3, baseY + 8);
        c.quadraticCurveTo(r.width / 2, baseY + 8 + sag * 40, r.width - 3, baseY + 8);
        c.stroke();
      }
      if (!hide && interacted) {
        var cs = getComputedStyle(input);
        var padL = parseFloat(cs.paddingLeft) || 12;
        var spacing = spacingFor(r.width, padL, input.value.length);
        for (var i = 0; i < input.value.length; i++) {
          var x = padL + spacing / 2 + i * spacing;
          if (x > r.width - 14) break;
          var t = Math.min(1, x / r.width);
          var y = oy + input.offsetHeight / 2 + 2 * t * (1 - t) * sag * 40;
          c.fillStyle = opts.dot || '#fff';
          c.beginPath(); c.arc(x, y, Math.min(4.5, spacing * 0.32), 0, 7); c.fill();
        }
      }
      if (focused && Math.floor(Date.now() / 530) % 2 === 0) {
        var cs2 = getComputedStyle(input);
        var pad2 = parseFloat(cs2.paddingLeft) || 12;
        var sel = interacted ? (input.selectionStart == null ? input.value.length : input.selectionStart) : 0;
        var cxp = pad2 + sel * spacingFor(r.width, pad2, input.value.length) + 2;
        var tc = Math.min(1, cxp / r.width);
        var cyp = oy + input.offsetHeight / 2 + 2 * tc * (1 - tc) * sag * 40;
        c.strokeStyle = opts.caret || '#fff'; c.lineWidth = 1.5;
        c.beginPath(); c.moveTo(cxp, cyp - 9); c.lineTo(cxp, cyp + 9); c.stroke();
      }
    }
    requestAnimationFrame(draw);
  }
  requestAnimationFrame(draw);
  function overlay() {
    var fx = document.createElement('canvas');
    fx.style.cssText = 'position:fixed;inset:0;width:100%;height:100%;pointer-events:none;z-index:9999';
    document.body.appendChild(fx);
    var dpr = window.devicePixelRatio || 1;
    fx.width = innerWidth * dpr; fx.height = innerHeight * dpr;
    var c = fx.getContext('2d'); c.scale(dpr, dpr);
    return { fx: fx, c: c, W: innerWidth, H: innerHeight };
  }
  function startDots() {
    var r = input.getBoundingClientRect();
    var cs = getComputedStyle(input);
    var padL = parseFloat(cs.paddingLeft) || 12;
    var n = Math.max(8, input.value.length);
    var pts = [];
    var sp = spacingFor(r.width, padL, input.value.length);
    for (var i = 0; i < n; i++)
      pts.push({ x: r.left + padL + sp / 2 + (i % Math.max(1, input.value.length || 1)) * sp, y: r.top + r.height / 2 });
    return pts;
  }
  var ease = function (t) { return 1 - Math.pow(1 - t, 3); };
  return {
    throwOut: function () {
      hide = true;
      var o = overlay(), c = o.c;
      var ps = startDots().map(function (p) {
        return { x: p.x, y: p.y, vx: (Math.random() - 0.35) * 6, vy: -5 - Math.random() * 6 };
      });
      (function anim() {
        c.clearRect(0, 0, o.W, o.H);
        var alive = false;
        ps.forEach(function (p) {
          p.vy += 0.32; p.x += p.vx; p.y += p.vy;
          if (p.y > o.H - 10) { p.y = o.H - 10; p.vy *= -0.55; p.vx *= 0.8; }
          if (Math.abs(p.vy) > 0.6 || p.y < o.H - 14) alive = true;
          c.fillStyle = '#fff'; c.beginPath(); c.arc(p.x, p.y, 6, 0, 7); c.fill();
        });
        if (alive) requestAnimationFrame(anim);
        else setTimeout(function () { o.fx.remove(); }, 500);
      })();
      setTimeout(function () { input.value = ''; hide = false; }, 80);
    },
    succeed: function () {
      interacted = true; forceGreen = true; target = 0; color = '#39e75f';
      var self = this;
      return new Promise(function (res) {
        setTimeout(function () { self._succeedNow().then(res); }, 380);
      });
    },
    _succeedNow: function () {
      hide = true;
      var o = overlay(), c = o.c;
      var cx = o.W / 2, cy = o.H / 2;
      var A = { x: cx - 52, y: cy + 4 }, B = { x: cx - 16, y: cy + 40 }, C = { x: cx + 60, y: cy - 40 };
      var l1 = Math.hypot(B.x - A.x, B.y - A.y), l2 = Math.hypot(C.x - B.x, C.y - B.y), tot = l1 + l2;
      var at = function (f) {
        var d = f * tot;
        return d <= l1
          ? { x: A.x + (B.x - A.x) * d / l1, y: A.y + (B.y - A.y) * d / l1 }
          : { x: B.x + (C.x - B.x) * (d - l1) / l2, y: B.y + (C.y - B.y) * (d - l1) / l2 };
      };
      var starts = startDots();
      var n = Math.max(20, starts.length);
      var ps = [];
      for (var i = 0; i < n; i++) {
        var s = starts[i % starts.length];
        ps.push({ x: s.x, y: s.y, t: i / (n - 1) });
      }
      return new Promise(function (resolve) {
        var t0 = null;
        (function anim(ts) {
          if (!t0) t0 = ts;
          var el = (ts - t0) / 1000;
          c.clearRect(0, 0, o.W, o.H);
          c.fillStyle = 'rgba(4,20,40,.55)'; c.fillRect(0, 0, o.W, o.H);
          var rp = ease(Math.min(1, el / 1.1));
          c.strokeStyle = '#39e75f'; c.lineWidth = 5; c.lineCap = 'round';
          c.beginPath(); c.arc(cx, cy, 94, -Math.PI / 2, -Math.PI / 2 + rp * Math.PI * 2); c.stroke();
          var fuse = Math.min(1, Math.max(0, (el - 1.0) / 0.5));
          ps.forEach(function (p, i) {
            var local = Math.min(1, Math.max(0, (el - i * 0.03) / 0.9));
            var e = ease(local), slot = at(p.t);
            var x = p.x + (slot.x - p.x) * e;
            var y = p.y + (slot.y - p.y) * e - Math.sin(e * Math.PI) * 24;
            if (fuse < 1) {
              c.globalAlpha = 1 - fuse; c.fillStyle = '#fff';
              c.beginPath(); c.arc(x, y, 6, 0, 7); c.fill(); c.globalAlpha = 1;
            }
          });
          if (fuse > 0) {
            var sp = ease(fuse);
            c.strokeStyle = '#fff'; c.lineWidth = 13; c.lineCap = 'round'; c.lineJoin = 'round';
            c.beginPath();
            var steps = 80;
            for (var i = 0; i <= Math.max(1, steps * sp); i++) {
              var pt = at(i / steps);
              if (i) c.lineTo(pt.x, pt.y); else c.moveTo(pt.x, pt.y);
            }
            c.stroke();
          }
          if (el < 1.9) requestAnimationFrame(anim);
          else { o.fx.remove(); resolve(); }
        })(performance.now());
      });
    }
  };
}

document.addEventListener('DOMContentLoaded', () => {
  const pc = document.getElementById('pw-cur');
  if (pc) window._pwCurFx = pwfxAttach(pc);
  const pn = document.getElementById('pw-new');
  if (pn) window._pwNewFx = pwfxAttach(pn, {weak: p => subhubWeak(p, '')});
  const lf = document.getElementById('login-form');
  const lfFx = lf ? pwfxAttach(lf.password) : null;
  if (lf) lf.addEventListener('submit', async ev => {
    ev.preventDefault();
    const username = lf.username.value.trim();
    const plain = lf.password.value;
    let pre;
    try { pre = await subhubPrehash(username, plain); }
    catch (e) { subhubPwErr(lf, '当前浏览器不支持安全加密（需 HTTPS），无法登录'); return; }
    const fd = new URLSearchParams(new FormData(lf));
    fd.set('password', pre); fd.set('pw_alg', SUBHUB_PW_ALG);
    const send = async () => {
      const r = await fetch('/login', {method: 'POST', body: fd,
        headers: {'X-SubHub-Login': '1'}});
      return r.json();
    };
    try {
      let j = await send();
      if (j.need_legacy) {  // one-time migration resubmit over TLS
        fd.set('pw_legacy_plain', plain);
        j = await send();
      }
      if (j.ok) { await lfFx.succeed(); location.href = '/'; return; }
      if (j.need_2fa) {
        lf.style.display = 'none';
        const tf = document.getElementById('totp-form');
        tf.style.display = 'block';
        tf.code.focus();
        return;
      }
      lfFx.throwOut();
      if (j.error === 'banned') subhubPwErr(lf, '账号已被封禁' + (j.reason ? '：' + j.reason : ''));
      else if (j.error === 'locked') subhubPwErr(lf, '失败次数太多，请 10 分钟后再试');
      else if (j.error === 'csrf') location.href = '/login?error=csrf';
      else subhubPwErr(lf, '用户名或密码不对');
    } catch (e) { subhubPwErr(lf, '网络错误，请重试'); }
  });
  const tf = document.getElementById('totp-form');
  if (tf) tf.addEventListener('submit', async ev => {
    ev.preventDefault();
    const fd = new URLSearchParams(new FormData(tf));
    try {
      const r = await fetch('/login', {method: 'POST', body: fd,
        headers: {'X-SubHub-Login': '1'}});
      const j = await r.json();
      if (j.ok) { location.href = '/'; return; }
      if (j.error === 'locked') subhubPwErr(tf, '失败次数太多，请 10 分钟后再试');
      else if (j.error === '2fa_expired') location.href = '/login?error=2fa_expired';
      else subhubPwErr(tf, '验证码不对，请重试');
    } catch (e) { subhubPwErr(tf, '网络错误，请重试'); }
  });
  const rf = document.getElementById('register-form');
  const rfFx = rf ? pwfxAttach(rf.password, {weak: p => subhubWeak(p, rf.username.value.trim())}) : null;
  if (rf) rf.addEventListener('submit', async ev => {
    ev.preventDefault();
    const username = rf.username.value.trim();
    const plain = rf.password.value;
    if (plain.length < 8) { subhubPwErr(rf, '密码至少 8 位'); return; }
    if (plain !== rf.password2.value) { subhubPwErr(rf, '两次输入的密码不一致'); return; }
    if (subhubWeak(plain, username)) {
      rfFx.throwOut();
      subhubPwErr(rf, '密码太常见或太弱，请换一个更复杂的密码'); return; }
    let pre;
    try { pre = await subhubPrehash(username, plain); }
    catch (e) { subhubPwErr(rf, '当前浏览器不支持安全加密（需 HTTPS），无法注册'); return; }
    await rfFx.succeed();
    rf.password.value = pre; rf.password2.value = pre;
    const h = document.createElement('input');
    h.type = 'hidden'; h.name = 'pw_alg'; h.value = SUBHUB_PW_ALG;
    rf.appendChild(h);
    rf.submit();
  });
});
"""
PW_JS = "<script>" + _PW_JS_BODY + "</script>"

LOGIN_HTML = """<!doctype html><html lang="zh"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>SubHub 登录</title><link rel="icon" href="/favicon.svg" type="image/svg+xml"><meta name="theme-color" content="#0f172a"><style>{css}</style></head><body>
<div class="wrap"><div class="login"><h1>🔗 SubHub</h1>
<div class="sub">个人订阅聚合 · 请登录<span style="display:inline-block;background:#14532d;color:#86efac;border-radius:999px;padding:2px 10px;font-size:12px;margin-left:6px;vertical-align:middle">免费开放注册</span></div>
<div class="card"><form method="post" action="/login" id="login-form" autocomplete="off">
<input type="hidden" name="preauth" value="{preauth}">
<label>用户名</label><input type="text" name="username" autocomplete="off" data-lpignore="true" data-1p-ignore readonly onfocus="this.removeAttribute('readonly')" required>
<label>密码</label><input type="password" name="password" autocomplete="off" data-lpignore="true" data-1p-ignore readonly onfocus="this.removeAttribute('readonly')" required>
{error}<div class="row"><button type="submit" style="width:100%">登录</button></div>
</form>
<form method="post" action="/login" id="totp-form" style="display:{twofa_display}">
<input type="hidden" name="preauth" value="{preauth}">
<input type="hidden" name="step" value="2fa">
<label>两步验证</label>
<div class="meta" style="margin:4px 0">请输入验证器 App 里的 6 位验证码；手机不在身边时可用恢复码（xxxx-xxxx）。</div>
<input type="text" name="code" autocomplete="one-time-code" inputmode="numeric"
 autocapitalize="off" spellcheck="false" placeholder="6 位验证码 / 恢复码" required>
<div class="row"><button type="submit" style="width:100%">验证并登录</button></div>
<div class="meta" style="margin-top:10px"><a href="/login" style="color:#7dd3fc">返回重新登录</a></div>
</form>{register_link}</div></div></div>{pw_js}</body></html>"""

REGISTER_HTML = """<!doctype html><html lang="zh"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>SubHub 注册</title><link rel="icon" href="/favicon.svg" type="image/svg+xml"><meta name="theme-color" content="#0f172a"><style>{css}</style></head><body>
<div class="wrap"><div class="login"><h1>🔗 SubHub</h1>
<div class="sub">注册账号 · 聚合你自己的订阅<span style="display:inline-block;background:#14532d;color:#86efac;border-radius:999px;padding:2px 10px;font-size:12px;margin-left:6px;vertical-align:middle">免费开放注册</span></div>
<div class="card"><form method="post" action="/register" id="register-form" autocomplete="off">
<input type="hidden" name="preauth" value="{preauth}">
<label>用户名（3-20 位字母/数字/下划线）</label>
<input type="text" name="username" autocomplete="off" data-lpignore="true" data-1p-ignore readonly onfocus="this.removeAttribute('readonly')" required pattern="[A-Za-z0-9_]{{3,20}}">
<label>密码（至少 8 位）</label>
<input type="password" name="password" autocomplete="off" data-lpignore="true" data-1p-ignore readonly onfocus="this.removeAttribute('readonly')" required minlength="8">
<label>确认密码</label>
<input type="password" name="password2" autocomplete="off" data-lpignore="true" data-1p-ignore readonly onfocus="this.removeAttribute('readonly')" required minlength="8">
<label style="display:block;margin:10px 0"><input type="checkbox" name="use_shared" value="1">
 使用其他用户共享的节点（可选，勾选后合并链接会包含大家共享的订阅）</label>
<div class="meta" style="border:1px solid #334155;border-radius:10px;padding:10px;line-height:1.7">
<b>免责声明与使用约定</b><br>
1. 本站仅为个人订阅聚合工具，不提供、不出售任何代理节点或翻墙服务；本站不存储、不转发用户的网络流量，节点均由用户自行添加，流量由用户设备直连其订阅服务商。<br>
2. 用户只能添加自己合法取得的订阅，并自行承担使用后果；严禁将本站及共享功能用于任何违反所在国家/地区法律法规的用途，包括但不限于访问违法信息、实施网络攻击、诈骗、侵权等。<br>
3. 共享节点由其他用户自愿分享，本站不对共享节点的可用性、安全性作任何保证；通过共享节点产生的流量与行为由使用者本人负责。<br>
4. 管理员有权在不另行通知的情况下删除违规账号及其数据，并配合有关部门依法调查。<br>
5. 注册即视为已阅读并同意以上约定；不同意请勿注册。
</div>
<label style="display:block;margin:10px 0"><input type="checkbox" name="agree" value="1" required>
 我已阅读并同意免责声明与使用约定</label>
{error}<div class="row"><button type="submit" style="width:100%">注册</button></div>
</form><div class="meta" style="margin-top:12px">已有账号？<a href="/login" style="color:#7dd3fc">去登录</a></div>
</div></div></div>{pw_js}</body></html>"""


def fmt_bytes(n):
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if abs(n) < 1024:
            return f"{n:.1f} {unit}" if unit != "B" else f"{int(n)} B"
        n /= 1024
    return f"{n:.1f} PB"


def fmt_time(ts):
    try:
        if not ts or not math.isfinite(float(ts)):
            return "从未"
        return time.strftime("%Y-%m-%d %H:%M", time.localtime(float(ts)))
    except Exception:
        return "从未"


def announcement_html(data):
    ann = data.get("announcement") or {}
    text = str(ann.get("text", "")).strip()
    if not text:
        return ""
    body = html.escape(text).replace("\n", "<br>")
    updated = fmt_time(ann.get("updated", 0))
    return (f'<div class="card announce"><h2>📢 公告</h2>'
            f'<div class="body">{body}</div>'
            f'<div class="meta">发布于 {updated}</div></div>')


def node_panel_html(user, shared_subs):
    """Small panel: node name, IP, latency to this server, status."""
    rows = []
    seen = set()
    sources = [(s, s["name"]) for s in user["subs"] if s.get("enabled", True)]
    sources += [(s, f"{s['name']}（共享）") for s in shared_subs if s.get("enabled", True)]
    for sub, label in sources:
        health = sub.get("health") or {}
        for uri in sub.get("uris", []):
            name = uri_name(uri)
            key = (label, name, uri.split("#")[0])
            if key in seen:
                continue
            seen.add(key)
            scheme = uri.split("://", 1)[0].lower()
            ep = uri_endpoint(uri)
            entry = health.get(f"{ep[0]}:{ep[1]}") if ep else None
            if is_info_node(name):
                status, rank = "信息节点", 3
            elif scheme in UDP_SCHEMES:
                status, rank = "UDP 未测", 2
            elif entry and entry.get("ok"):
                status, rank = "正常", 0
            elif entry:
                status, rank = "不可达", 4
            else:
                status, rank = "未检测", 1
            sni = ""
            try:
                query = urllib.parse.parse_qs(urllib.parse.urlparse(uri).query)
                sni = (query.get("sni") or query.get("host") or query.get("peer") or [""])[0]
                if not sni and scheme == "vmess":
                    obj = json.loads(_b64decode_loose(uri[8:]))
                    sni = obj.get("sni") or obj.get("host") or ""
            except Exception:
                sni = ""
            rows.append({
                "name": name, "source": label, "status": status, "rank": rank, "sni": sni,
                "host": ep[0] if ep else "?", "port": ep[1] if ep else "?",
                "ip": (entry or {}).get("ip") or (ep[0] if ep else "?"),
                "ms": (entry or {}).get("ms"),
            })
    if not rows:
        return ""
    rows.sort(key=lambda r: (r["rank"], r["ms"] if r["ms"] is not None else 10 ** 9))
    ok_count = sum(1 for r in rows if r["status"] == "正常")
    body = "".join(
        f'<tr><td>{html.escape(r["name"])}</td>'
        f'<td>{html.escape(str(r["ip"]))}:{r["port"]}</td>'
        f'<td>{str(r["ms"]) + " ms" if r["ms"] is not None else "—"}</td>'
        f'<td class="{"ok" if r["status"] == "正常" else "err" if r["status"] == "不可达" else ""}">'
        f'{r["status"]}</td><td>{html.escape(r["source"])}</td></tr>'
        for r in rows[:300])
    return (f'<div class="card"><h2>节点状态</h2>'
            f'<div class="meta">共 {len(rows)} 个节点，正常 {ok_count} 个；'
            f'延迟为本服务器到节点解析 IP 的 TCP 连接耗时（不含 DNS 解析），按延迟排序。'
            f'点订阅卡片上的「检测可用性」可刷新。</div>'
            f'<div style="overflow:auto;max-height:420px"><table '
            f'style="width:100%;border-collapse:collapse;font-size:13px">'
            f'<tr><th align="left">节点</th><th align="left">解析 IP:端口</th>'
            f'<th align="left">延迟</th><th align="left">状态</th><th align="left">来源</th></tr>'
            f'{body}</table></div></div>')


def dashboard_html(data, username, user, base_url, csrf):
    shared_subs = shared_subscriptions(data, user)
    uris, proxies, _, removed = merged_nodes(user, shared_subs)
    token = user["token"]
    cards = []
    for sub in user["subs"]:
        try:
            host = urllib.parse.urlparse(decrypt_url(sub)).hostname or ""
        except Exception:
            host = ""
        enabled = sub.get("enabled", True)
        traffic = sub.get("traffic") or {}
        traffic_html = ""
        if traffic.get("total"):
            used = traffic.get("upload", 0) + traffic.get("download", 0)
            pct = min(100, used * 100 // max(1, traffic["total"]))
            expire = fmt_time(traffic["expire"]) if traffic.get("expire") else "—"
            traffic_html = (f'<div class="bar"><i style="width:{pct}%"></i></div>'
                            f'<div class="meta">已用 {fmt_bytes(used)} / {fmt_bytes(traffic["total"])}'
                            f'（{pct}%）· 到期 {expire}</div>')
        status = (f'<span class="err">刷新失败：{html.escape(sub["error"])}</span>'
                  if sub.get("error") else '<span class="ok">正常</span>')
        is_shared = sub.get("shared", bool(user.get("admin")))
        label = "共享中（点击取消）" if is_shared else "共享给所有人"
        share_btn = (f'<button class="small ghost" '
                     f'onclick="act(\'toggle-share\',\'{sub["id"]}\')">{label}</button>')
        health = sub.get("health") or {}
        if health:
            alive = sum(1 for v in health.values() if v.get("ok"))
            health_html = (f'<div class="meta">可用性检测（{fmt_time(sub.get("health_checked", 0))}）：'
                           f'可连通 {alive} / 不通 {len(health) - alive} 个入口'
                           f'{"，不通的已从合并订阅剔除" if user.get("clean", True) else ""}</div>')
        else:
            health_html = '<div class="meta">可用性：尚未检测</div>'
        cards.append(f"""
<div class="card"><h2>{html.escape(sub['name'])}
<span class="badge{'' if enabled else ' off'}">{'启用中' if enabled else '已停用'}</span></h2>
<div class="meta">来源：{html.escape(host)} · 节点 {len(sub.get('uris', []))} 个
（Clash {len(sub.get('proxies', []))} 个）· 上次刷新 {fmt_time(sub.get('updated', 0))} · {status}</div>
{traffic_html}{health_html}
<div class="row">
<button class="small ghost" onclick="act('refresh','{sub['id']}')">刷新</button>
<button class="small ghost" onclick="act('check','{sub['id']}')">检测可用性</button>
<button class="small ghost" onclick="act('toggle','{sub['id']}')">{'停用' if enabled else '启用'}</button>
<button class="small danger" onclick="if(confirm('删除这个订阅？'))act('delete','{sub['id']}')">删除</button>
{share_btn}
</div></div>""")
    if not cards:
        cards.append('<div class="card"><div class="meta">你还没有自己的订阅，在下面添加。'
                     '管理员共享的节点已经包含在你的合并链接里。</div></div>')
    available_shared = shared_subscriptions(data, user, respect_opt=False)
    if available_shared and not user.get("use_shared", False):
        total = sum(len(s.get("uris", [])) for s in available_shared if s.get("enabled", True))
        cards.insert(0, f'<div class="card"><h2>共享订阅</h2>'
                        f'<div class="meta">有 {len(available_shared)} 个其他用户共享的订阅'
                        f'（共 {total} 个节点）可用，目前未加入你的合并链接。</div>'
                        f'<div class="row"><button class="small" onclick="enableShared()">'
                        f'使用共享节点</button></div></div>')
    if shared_subs:
        rows = "".join(
            f'<div class="row" style="justify-content:space-between">'
            f'<span>{html.escape(s["name"])}<span class="badge">来自 {html.escape(s.get("_owner", ""))}</span></span>'
            f'<span class="meta">{len(s.get("uris", []))} 个节点</span></div>'
            for s in shared_subs if s.get("enabled", True))
        cards.insert(0, f'<div class="card"><h2>共享订阅</h2>{rows}'
                        f'<div class="meta">以上节点已自动包含在你的合并链接中，无需添加。</div></div>')
    totp_on = user_totp_enabled(user)
    recovery_left = sum(1 for r in (user.get("totp") or {}).get("recovery", [])
                        if not r.get("used"))
    prefix_checked = "checked" if user.get("prefix", True) else ""
    clean_checked = "checked" if user.get("clean", True) else ""
    use_shared_checked = "checked" if user.get("use_shared", False) else ""
    fastest_options = "".join(
        f'<option value="{n}"{" selected" if int(user.get("fastest", 0) or 0) == n else ""}>'
        f'{"关闭（全部节点）" if n == 0 else f"最快 {n} 个"}</option>'
        for n in (0, 10, 15, 20, 30, 50, 100))
    admin_html = ""
    if user.get("admin"):
        reg_checked = "checked" if data.get("registration_open", True) else ""
        user_rows = []
        for uname, u in sorted(data["users"].items(),
                               key=lambda kv: decrypt_username(kv[1])):
            role = "管理员" if u.get("admin") else "用户"
            delete_btn = "" if u.get("admin") else (
                f'<button class="small danger" onclick="deleteUser(\'{html.escape(decrypt_username(u))}\')">删除</button>')
            banned = u.get("banned") or {}
            ban_btn = "" if u.get("admin") else (
                f'<button class="small ghost" onclick="unbanUser(\'{html.escape(decrypt_username(u))}\')">解封</button>'
                if banned else
                f'<button class="small danger" onclick="banUser(\'{html.escape(decrypt_username(u))}\')">封号</button>')
            ban_badge = (f'<span class="badge">已封禁：{html.escape(str(banned.get("reason", ""))[:220])}</span>'
                         if banned else "")
            totp_badge = ('<span class="badge">2FA</span>'
                          if user_totp_enabled(u) else "")
            reset_2fa_btn = (
                f'<button class="small ghost" onclick="adminReset2fa(\'{html.escape(decrypt_username(u))}\')">重置2FA</button>'
                if user_totp_enabled(u) else "")
            user_rows.append(
                f'<div class="row" style="justify-content:space-between">'
                f'<span>{html.escape(decrypt_username(u))}<span class="badge">{role}</span>{totp_badge}{ban_badge}'
                f'<span class="badge">{html.escape(u.get("reg_ip") or "IP未记录")}</span></span>'
                f'<span class="meta">{len(u["subs"])} 个订阅 · 注册IP {html.escape(u.get("reg_ip") or "未记录")} · 注册于 {fmt_time(u.get("created", 0))}</span>'
                f'{reset_2fa_btn}{ban_btn}{delete_btn}</div>')
        ann_text = html.escape(str((data.get("announcement") or {}).get("text", "")))
        admin_html = f"""
<div class="card"><h2>管理员</h2>
<label><input type="checkbox" id="reg-open" {reg_checked} onchange="setRegOpen()">
 开放注册（关闭后新用户不能注册，已注册用户不受影响）</label>
<label style="display:block;margin-top:14px">公告（只显示在登录后所有用户后台顶部，未登录看不到，留空清除）</label>
<textarea id="announce-text" name="subhub-announcement" autocomplete="off" rows="4" maxlength="2000" placeholder="输入公告内容，支持换行">{ann_text}</textarea>
<div class="row"><button class="small" onclick="setAnnouncement(false)">发布公告</button>
<button class="small ghost" onclick="setAnnouncement(true)">清除公告</button></div>
<label style="display:block;margin-top:14px">创建账号（管理员直接建号，不受开放注册开关影响）</label>
<div class="row"><input type="text" id="new-user-name" autocomplete="off" placeholder="用户名（3-20位小写字母/数字/下划线）" style="flex:1">
<input type="password" id="new-user-pw" autocomplete="new-password" placeholder="初始密码（至少8位）" style="flex:1">
<button class="small" onclick="createUser()">创建账号</button></div>
<div style="margin-top:10px">{''.join(user_rows)}</div>
<div class="meta" id="msg3"></div></div>"""
    return f"""<!doctype html><html lang="zh"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>SubHub 订阅聚合</title><link rel="icon" href="/favicon.svg" type="image/svg+xml"><meta name="theme-color" content="#0f172a"><style>{PAGE_CSS}</style></head><body>
<div class="wrap">
<h1>🔗 SubHub</h1><div class="sub">你好，{html.escape(username)}。把你的多个订阅合并成一个链接，客户端填一次就行。节点每 2 小时自动刷新。</div>
{announcement_html(data)}
<div class="stats">
<div class="stat"><b>{len(user['subs'])}</b><span>订阅源</span></div>
<div class="stat"><b>{len(uris)}</b><span>合并节点（通用）</span></div>
<div class="stat"><b>{len(proxies)}</b><span>合并节点（Clash）</span></div>
<div class="stat"><b>{removed}</b><span>已剔除无用节点</span></div>
</div>
<div class="card" style="margin-top:16px"><h2>合并后的订阅链接</h2>
<label>通用订阅 · 备用入口（v2rayN / Shadowrocket / sing-box 等）</label>
<div class="linkrow"><input type="text" readonly autocomplete="off" id="u1" value="https://sub.example.com/sub/{token}">
<button class="small" onclick="copy('u1')">复制</button></div>
<label>Clash / Mihomo 订阅 · 备用入口</label>
<div class="linkrow"><input type="text" readonly autocomplete="off" id="u2" value="https://sub.example.com/clash/{token}">
<button class="small" onclick="copy('u2')">复制</button></div>
<label>通用订阅 · sub 域名入口</label>
<div class="linkrow"><input type="text" readonly autocomplete="off" id="u3" value="https://sub.example.org/sub/{token}">
<button class="small" onclick="copy('u3')">复制</button></div>
<label>Clash / Mihomo 订阅 · sub 域名入口</label>
<div class="linkrow"><input type="text" readonly autocomplete="off" id="u4" value="https://sub.example.org/clash/{token}">
<button class="small" onclick="copy('u4')">复制</button></div>
<div class="meta">链接里带密钥，不要发给别人。泄露了就在下面重置。</div></div>

{''.join(cards)}
<div class="card"><h2>添加订阅</h2>
<label>名称（会作为节点名前缀）</label><input type="text" id="new-name" name="subhub-new-name" autocomplete="off" autocapitalize="off" spellcheck="false" data-lpignore="true" data-1p-ignore data-form-type="other" readonly onfocus="this.removeAttribute('readonly')" placeholder="例如：机场A">
<label>订阅链接</label><input type="url" id="new-url" name="subhub-new-url" autocomplete="off" autocapitalize="off" spellcheck="false" data-lpignore="true" data-1p-ignore data-form-type="other" readonly onfocus="this.removeAttribute('readonly')" placeholder="https://...">
<label style="display:block;margin:8px 0"><input type="checkbox" id="new-shared">
 共享给所有用户（其他注册用户的合并链接也会包含这个订阅的节点）</label>
<div class="row"><button onclick="addSub()">添加并刷新</button>
<button class="ghost" onclick="act('refresh-all','')">刷新全部</button>
<button class="ghost" onclick="act('check-all','')">检测全部可用性</button></div>
<div class="meta" id="msg"></div></div>
<div class="card"><h2>设置</h2>
<label><input type="checkbox" id="prefix" {prefix_checked} onchange="setPrefix()">
 节点名前加 [订阅名] 前缀（防重名）</label><br>
<label><input type="checkbox" id="clean" {clean_checked} onchange="setClean()">
 自动剔除无用节点（信息节点 / 重复 / TCP 不通，刷新时自动检测）</label><br>
<label><input type="checkbox" id="use-shared" {use_shared_checked} onchange="setUseShared()">
 使用其他用户共享的节点（关掉后合并链接只包含自己的订阅）</label><br>
<label>只保留最快节点（按服务器 TCP 延迟排序）：
<select id="fastest" onchange="setFastest()" style="padding:6px;border-radius:8px">
{fastest_options}</select></label>
<div class="row"><button class="ghost small" onclick="if(confirm('重置后旧链接立即失效，确定？'))act('regen-token','')">重置订阅链接密钥</button></div>
<label style="display:block;margin-top:14px">修改登录密码</label>
<input type="password" id="pw-cur" placeholder="当前密码" autocomplete="off" data-lpignore="true" data-1p-ignore readonly onfocus="this.removeAttribute('readonly')">
<input type="password" id="pw-new" placeholder="新密码（至少 10 位）" autocomplete="off" data-lpignore="true" data-1p-ignore readonly onfocus="this.removeAttribute('readonly')">
<div class="row"><button class="ghost small" onclick="changePw()">修改密码</button>
<form method="post" action="/logout" style="display:inline">
<input type="hidden" name="csrf" value="{csrf}">
<button class="ghost small" type="submit">退出登录</button></form></div>
<div class="meta" id="msg2"></div></div>
<div class="card"><h2>两步验证（2FA）</h2>
<div class="meta">状态：{'<span class="ok">已开启</span>，恢复码剩余 ' + str(recovery_left) + ' 个。登录时除密码外还要输入验证器 App 的 6 位验证码。' if totp_on else '未开启。开启后登录时除密码外还要输入验证器 App（如 Google Authenticator / Microsoft Authenticator / 1Password）的 6 位验证码。'}</div>
<div id="totp-setup-box"></div>
<div id="totp-recovery-box"></div>
<label style="display:block;margin-top:12px">验证码（开启/关闭/重置恢复码时填写）</label>
<input type="text" id="totp-code" autocomplete="one-time-code" inputmode="numeric"
 autocapitalize="off" spellcheck="false" placeholder="6 位验证码 / 恢复码">
<div class="row">
{'' if totp_on else '<button class="ghost small" onclick="totpSetup()">开启两步验证</button><button class="small" onclick="totpEnable()">输入验证码并启用</button>'}
{'<button class="ghost small" onclick="totpRecovery()">重置恢复码</button><button class="danger small" onclick="totpDisable()">关闭两步验证</button>' if totp_on else ''}
</div>
<div class="meta">{'关闭需要：在上面「修改登录密码」处填当前密码，并在这里填验证码。' if totp_on else '点「开启」后用验证器 App 扫码（或手动输入密钥），再填 App 显示的 6 位验证码启用。'}</div>
<div class="meta" id="msg4"></div></div>
{admin_html}
</div>
<script>
const CSRF = "{csrf}";
const SUBHUB_USER = {json.dumps(username)};
{_PW_JS_BODY}
async function post(path, body) {{
  try {{
    const r = await fetch(path, {{method:'POST', headers:{{'Content-Type':'application/json','X-CSRF':CSRF}},
      body: JSON.stringify(body || {{}})}});
    const data = await r.json().catch(() => null);
    if (!data) return {{ok:false, error:'服务器返回异常（HTTP ' + r.status + '），请刷新页面重试'}};
    return data;
  }} catch (e) {{
    return {{ok:false, error:'网络请求失败，请检查连接后重试'}};
  }}
}}
function copy(id) {{ const el = document.getElementById(id); el.select();
  navigator.clipboard.writeText(el.value); el.value = '已复制 ✓';
  setTimeout(() => location.reload(), 800); }}
async function act(action, id) {{
  document.getElementById('msg').textContent = '处理中…';
  const r = await post('/api/' + action, {{id}});
  if (r.ok) location.reload();
  else document.getElementById('msg').innerHTML = '<span class="err">' + r.error + '</span>';
}}
async function addSub() {{
  const name = document.getElementById('new-name').value.trim();
  const url = document.getElementById('new-url').value.trim();
  if (!name || !url) {{ document.getElementById('msg').textContent = '名称和链接都要填'; return; }}
  document.getElementById('msg').textContent = '正在拉取订阅…';
  const r = await post('/api/add', {{name, url, shared: document.getElementById('new-shared').checked}});
  if (r.ok) location.reload();
  else document.getElementById('msg').innerHTML = '<span class="err">' + r.error + '</span>';
}}
async function setClean() {{
  document.getElementById('msg2').textContent = '正在检测节点可用性…';
  const r = await post('/api/clean', {{clean: document.getElementById('clean').checked}});
  if (r.ok) location.reload();
  else {{ document.getElementById('msg2').innerHTML = '<span class="err">' + r.error + '</span>';
    setTimeout(() => location.reload(), 1600); }}
}}
async function enableShared() {{
  await post('/api/use-shared', {{use: true}});
  location.reload();
}}
async function setUseShared() {{
  await post('/api/use-shared', {{use: document.getElementById('use-shared').checked}});
  location.reload();
}}
async function setFastest() {{
  document.getElementById('msg2').textContent = '正在按延迟筛选…';
  const r = await post('/api/fastest', {{count: parseInt(document.getElementById('fastest').value)}});
  if (r.ok) location.reload();
  else {{ document.getElementById('msg2').innerHTML = '<span class="err">' + r.error + '</span>';
    setTimeout(() => location.reload(), 1600); }}
}}
async function setPrefix() {{
  await post('/api/prefix', {{prefix: document.getElementById('prefix').checked}});
  location.reload();
}}
async function setRegOpen() {{
  await post('/api/registration', {{open: document.getElementById('reg-open').checked}});
  location.reload();
}}
async function setAnnouncement(clear) {{
  const text = clear ? '' : document.getElementById('announce-text').value.trim();
  const r = await post('/api/announcement', {{text}});
  if (r.ok) location.reload();
  else document.getElementById('msg3').innerHTML = '<span class="err">' + r.error + '</span>';
}}
async function createUser() {{
  const uname = document.getElementById('new-user-name').value.trim().toLowerCase();
  const pw = document.getElementById('new-user-pw').value;
  const msg = document.getElementById('msg3');
  if (!/^[a-z0-9_]{{3,20}}$/.test(uname)) {{ msg.innerHTML = '<span class="err">用户名需 3-20 位小写字母/数字/下划线</span>'; return; }}
  if (pw.length < 8) {{ msg.innerHTML = '<span class="err">初始密码至少 8 位</span>'; return; }}
  let pre;
  try {{ pre = await subhubPrehash(uname, pw); }} catch (e) {{ msg.innerHTML = '<span class="err">浏览器不支持加密，请换浏览器</span>'; return; }}
  const r = await post('/api/create-user', {{username: uname, password: pre, pw_alg: SUBHUB_PW_ALG}});
  if (r.ok) location.reload();
  else msg.innerHTML = '<span class="err">' + r.error + '</span>';
}}
async function banUser(uname) {{
  const reason = prompt('封号原因（会显示给该用户，可留空）：', '');
  if (reason === null) return;
  if (!confirm('确认封号 ' + uname + '？封号后不能登录、订阅链接立即失效。')) return;
  const r = await post('/api/ban-user', {{username: uname, reason: reason}});
  if (r.ok) location.reload();
  else document.getElementById('msg3').innerHTML = '<span class="err">' + r.error + '</span>';
}}
async function unbanUser(uname) {{
  if (!confirm('确认解封 ' + uname + '？')) return;
  const r = await post('/api/unban-user', {{username: uname}});
  if (r.ok) location.reload();
  else document.getElementById('msg3').innerHTML = '<span class="err">' + r.error + '</span>';
}}
async function deleteUser(uname) {{
  if (!confirm('删除用户 ' + uname + ' 及其全部订阅？')) return;
  const r = await post('/api/delete-user', {{username: uname}});
  if (r.ok) location.reload();
  else document.getElementById('msg3').innerHTML = '<span class="err">' + r.error + '</span>';
}}
async function changePw() {{
  const cur = document.getElementById('pw-cur').value;
  const nw = document.getElementById('pw-new').value;
  const msg = document.getElementById('msg2');
  if (nw.length < 10) {{ if (window._pwNewFx) _pwNewFx.throwOut();
    msg.innerHTML = '<span class="err">新密码至少 10 位</span>'; return; }}
  if (subhubWeak(nw, SUBHUB_USER)) {{ if (window._pwNewFx) _pwNewFx.throwOut();
    msg.innerHTML = '<span class="err">密码太常见或太弱，请换一个更复杂的密码</span>'; return; }}
  let curPre, newPre;
  try {{
    curPre = await subhubPrehash(SUBHUB_USER, cur);
    newPre = await subhubPrehash(SUBHUB_USER, nw);
  }} catch (e) {{
    msg.innerHTML = '<span class="err">当前浏览器不支持安全加密（需 HTTPS）</span>'; return; }}
  let r = await post('/api/password', {{current: curPre, new: newPre, pw_alg: SUBHUB_PW_ALG}});
  if (r.need_legacy) {{
    r = await post('/api/password', {{current: curPre, new: newPre,
      pw_alg: SUBHUB_PW_ALG, current_plain: cur}});
  }}
  if (r.ok && window._pwNewFx) await _pwNewFx.succeed();
  if (!r.ok && window._pwCurFx) _pwCurFx.throwOut();
  msg.innerHTML = r.ok
    ? '<span class="ok">密码已修改</span>' : '<span class="err">' + r.error + '</span>';
  if (r.ok) {{ document.getElementById('pw-cur').value = '';
    document.getElementById('pw-new').value = ''; }}
}}
function totpMsg(htmlText) {{
  document.getElementById('msg4').innerHTML = htmlText;
}}
function showRecoveryCodes(codes) {{
  document.getElementById('totp-recovery-box').innerHTML =
    '<div class="meta" style="border:1px solid #b45309;border-radius:10px;padding:10px;margin-top:10px">' +
    '<b>恢复码（只显示这一次，请保存好）</b><br>' +
    '手机丢失时可用恢复码登录，每个只能用一次：<br>' +
    '<span style="font-family:monospace;font-size:15px;line-height:1.9">' +
    codes.join('<br>') + '</span></div>';
}}
async function totpSetup() {{
  const r = await post('/api/totp-setup', {{}});
  if (!r.ok) {{ totpMsg('<span class="err">' + r.error + '</span>'); return; }}
  document.getElementById('totp-setup-box').innerHTML =
    '<div style="text-align:center;margin:12px 0">' + (r.qr_svg || '') + '</div>' +
    '<div class="meta">用验证器 App 扫上面的二维码；扫不了就手动输入密钥：' +
    '<span style="font-family:monospace;word-break:break-all">' + r.secret + '</span><br>' +
    '然后在下面填 App 显示的 6 位验证码，点「输入验证码并启用」。密钥 10 分钟内有效。</div>';
  totpMsg('');
}}
async function totpEnable() {{
  const code = document.getElementById('totp-code').value.trim();
  const r = await post('/api/totp-enable', {{code}});
  if (!r.ok) {{ totpMsg('<span class="err">' + r.error + '</span>'); return; }}
  showRecoveryCodes(r.recovery_codes);
  totpMsg('<span class="ok">两步验证已开启。保存好上面的恢复码后刷新页面。</span>');
}}
async function totpRecovery() {{
  const code = document.getElementById('totp-code').value.trim();
  if (!confirm('重置后旧恢复码全部失效，确定？')) return;
  const r = await post('/api/totp-recovery', {{code}});
  if (!r.ok) {{ totpMsg('<span class="err">' + r.error + '</span>'); return; }}
  showRecoveryCodes(r.recovery_codes);
  totpMsg('<span class="ok">恢复码已重置，保存好上面的新恢复码。</span>');
}}
async function totpDisable() {{
  const cur = document.getElementById('pw-cur').value;
  const code = document.getElementById('totp-code').value.trim();
  if (!cur) {{ totpMsg('<span class="err">请先在上面「修改登录密码」处填当前密码</span>'); return; }}
  if (!confirm('确定关闭两步验证？')) return;
  let curPre;
  try {{ curPre = await subhubPrehash(SUBHUB_USER, cur); }}
  catch (e) {{ totpMsg('<span class="err">当前浏览器不支持安全加密（需 HTTPS）</span>'); return; }}
  let r = await post('/api/totp-disable',
    {{current: curPre, pw_alg: SUBHUB_PW_ALG, code}});
  if (r.need_legacy) {{
    r = await post('/api/totp-disable',
      {{current: curPre, pw_alg: SUBHUB_PW_ALG, code, current_plain: cur}});
  }}
  if (r.ok) location.reload();
  else totpMsg('<span class="err">' + r.error + '</span>');
}}
async function adminReset2fa(uname) {{
  if (!confirm('重置用户 ' + uname + ' 的两步验证？其验证器和恢复码将全部失效。')) return;
  const r = await post('/api/totp-admin-reset', {{username: uname}});
  if (r.ok) location.reload();
  else document.getElementById('msg3').innerHTML = '<span class="err">' + r.error + '</span>';
}}
</script></body></html>"""


class Handler(BaseHTTPRequestHandler):
    server_version = "SubHub"
    sys_version = ""
    protocol_version = "HTTP/1.1"

    def version_string(self):
        return "SubHub"  # no Python version disclosure

    def _client_ip(self):
        # Reachable only via the old server's Apache LAN proxy (+loopback).
        # Apache (mod_remoteip) appends the real client IP as the LAST
        # X-Forwarded-For entry; earlier entries and CF-Connecting-IP are
        # client-supplied and must not be trusted.
        forwarded = self.headers.get("X-Forwarded-For")
        if forwarded:
            candidate = forwarded.split(",")[-1].strip().strip("[]")
            try:
                return str(ipaddress.ip_address(candidate))
            except ValueError:
                pass
        return self.client_address[0]

    def log_message(self, fmt, *args):  # no access logging at all
        pass

    # -- helpers
    def _send(self, code, body, content_type="text/html; charset=utf-8", headers=None):
        if TEST_MODE and isinstance(body, str) and "text/html" in content_type:
            banner = ('<div style="background:#b45309;color:#fff;text-align:center;'
                      'padding:8px;font-weight:700">⚠️ 测试环境 TEST — 数据与正式站隔离，'
                      '新功能先在这里测</div>')
            body = body.replace("</head>", '<meta name="robots" content="noindex,nofollow"></head>', 1)
            body = re.sub(r"<body[^>]*>", lambda m: m.group(0) + banner, body, count=1)
            if LINK_BASE:
                body = body.replace("https://sub.example.com", LINK_BASE)
                body = body.replace("https://sub.example.org", LINK_BASE)
        if isinstance(body, str):
            body = body.encode()
        self.send_response(code)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("Strict-Transport-Security", "max-age=31536000")
        if TEST_MODE:
            self.send_header("X-Robots-Tag", "noindex, nofollow")
        self.send_header(
            "Content-Security-Policy",
            "default-src 'self'; script-src 'self' 'unsafe-inline'; "
            "style-src 'self' 'unsafe-inline'; img-src 'self' data:; "
            "connect-src 'self'; frame-ancestors 'none'; base-uri 'self'; "
            "form-action 'self'")
        if not headers or "Cache-Control" not in headers:
            self.send_header("Cache-Control", "no-store")
        for key, value in (headers or {}).items():
            self.send_header(key, value)
        self.end_headers()
        self.wfile.write(body)

    def _json(self, obj, code=200):
        self._send(code, json.dumps(obj, ensure_ascii=False), "application/json; charset=utf-8")

    def _redirect(self, location, headers=None):
        self._send(302, b"", headers={"Location": location, **(headers or {})})

    def _read_body(self):
        transfer = (self.headers.get("Transfer-Encoding") or "").strip().lower()
        if transfer and transfer != "identity":
            raise _HttpError(400, "不支持的 Transfer-Encoding")
        raw_length = self.headers.get("Content-Length")
        if raw_length is None:
            return b""
        try:
            length = int(str(raw_length).strip())
        except (TypeError, ValueError):
            raise _HttpError(400, "Content-Length 不合法")
        if length < 0:
            raise _HttpError(400, "Content-Length 不合法")
        if length > MAX_BODY_BYTES:
            raise _HttpError(413, "请求内容过大")
        body = self.rfile.read(length) if length else b""
        if len(body) != length:
            raise _HttpError(400, "请求内容不完整")
        return body

    def _parse_form(self, raw):
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            raise _HttpError(400, "表单编码不合法")
        try:
            pairs = urllib.parse.parse_qsl(
                text, keep_blank_values=True, max_num_fields=32)
        except ValueError:
            raise _HttpError(400, "表单字段过多")
        form = {}
        for key, value in pairs:
            if len(key) > 64 or len(value) > 4096:
                raise _HttpError(400, "表单字段过长")
            form[key] = value
        return form

    def _session_cookie(self):
        cookie = self.headers.get("Cookie") or ""
        match = re.search(r"(?:^|;\s*)subhub_session=([^;]+)", cookie)
        return match.group(1) if match else None

    def _preauth_cookie(self):
        cookie = self.headers.get("Cookie") or ""
        match = re.search(r"(?:^|;\s*)subhub_preauth=([^;]+)", cookie)
        return match.group(1) if match else None

    def _check_preauth(self, data, form):
        supplied = form.get("preauth", "")
        cookie_token = self._preauth_cookie()
        return bool(supplied) and bool(cookie_token) \
            and hmac.compare_digest(supplied, cookie_token) \
            and verify_preauth_token(data["secret"], supplied)

    def _preauth_set_cookie(self, data):
        token = make_preauth_token(data["secret"])
        header = (f"subhub_preauth={token}; Path=/; HttpOnly; SameSite=Lax; "
                  f"Max-Age={PREAUTH_TTL_SECONDS}; Secure")
        return token, header

    def _pending_2fa_cookie(self):
        cookie = self.headers.get("Cookie", "")
        match = re.search(r"(?:^|;\s*)subhub_2fa=([^;]+)", cookie)
        return match.group(1) if match else None

    def _make_pending_2fa(self, data, index):
        """Short-lived signed pending-2FA token (not a full session)."""
        expiry = str(int(time.time()) + TOTP_LOGIN_TTL_SECONDS)
        ver = data["users"][index].get("session_ver", 1)
        nonce = secrets.token_hex(8)
        sig = hmac.new(data["secret"].encode(),
                       f"2fa.{index}.{expiry}.{ver}.{nonce}".encode(),
                       hashlib.sha256).hexdigest()
        token = f"{expiry}.{index}.{nonce}.{sig}"
        header = (f"subhub_2fa={token}; Path=/; HttpOnly; SameSite=Lax; "
                  f"Max-Age={TOTP_LOGIN_TTL_SECONDS}; Secure")
        return token, header

    def _verify_pending_2fa(self, data):
        """Return user index for a valid pending-2FA cookie, else None."""
        token = self._pending_2fa_cookie()
        if not token:
            return None
        try:
            expiry, index, nonce, sig = token.split(".")
            if int(expiry) < time.time():
                return None
            user = data["users"].get(index)
            if not user or not user_totp_enabled(user):
                return None
            ver = user.get("session_ver", 1)
            expected = hmac.new(
                data["secret"].encode(),
                f"2fa.{index}.{expiry}.{ver}.{nonce}".encode(),
                hashlib.sha256).hexdigest()
            return index if hmac.compare_digest(sig, expected) else None
        except Exception:
            return None

    def _session_user(self, data):
        token = self._session_cookie()
        if not token:
            return None
        try:
            if _session_token_hash(token) in _prune_revoked_sessions(data):
                return None  # logged out: session revoked server-side
            parts = token.split(".")
            if len(parts) == 3:  # legacy pre-fix cookie: expiry.user.sig
                expiry, username, sig = parts
                nonce = None
            elif len(parts) == 4:  # current: expiry.user.nonce.sig
                expiry, username, nonce, sig = parts
            else:
                return None
            if int(expiry) < time.time():
                return None
            user = data["users"].get(username)
            if not user or user.get("banned"):
                return None
            message = f"{username}.{expiry}.{user.get('session_ver', 1)}"
            if nonce is not None:
                message += f".{nonce}"
            expected = hmac.new(data["secret"].encode(), message.encode(),
                                hashlib.sha256).hexdigest()
            return username if hmac.compare_digest(sig, expected) else None
        except Exception:
            return None

    def _make_session(self, data, username):
        expiry = str(int(time.time()) + 7 * 86400)
        ver = data["users"][username].get("session_ver", 1)
        # Nonce so a same-second re-login after logout is not reissued
        # the exact (revoked) token.
        nonce = secrets.token_hex(8)
        sig = hmac.new(data["secret"].encode(),
                       f"{username}.{expiry}.{ver}.{nonce}".encode(),
                       hashlib.sha256).hexdigest()
        return (f"subhub_session={expiry}.{username}.{nonce}.{sig}; Path=/; HttpOnly; "
                f"SameSite=Lax; Max-Age={7 * 86400}"
                + ("; Secure" if self.headers.get("X-Forwarded-Proto") == "https" else ""))

    def _csrf(self, data):
        seed = self._session_cookie() or ""
        return hmac.new(data["secret"].encode(), ("csrf" + seed).encode(),
                        hashlib.sha256).hexdigest()

    def _check_csrf(self, data, supplied):
        return bool(supplied) and hmac.compare_digest(supplied, self._csrf(data))

    def _base_url(self):
        proto = self.headers.get("X-Forwarded-Proto", "http")
        host = self.headers.get("Host", f"127.0.0.1:{PORT}")
        return f"{proto}://{host}"

    # -- routes
    def _dispatch(self, handler):
        try:
            handler()
        except (BrokenPipeError, ConnectionResetError):
            pass  # client went away; nothing sensible left to send
        except _HttpError as e:
            try:
                self._json({"ok": False, "error": e.message}, e.status)
            except (BrokenPipeError, ConnectionResetError):
                pass
        except Exception:
            try:
                self._json({"ok": False, "error": "服务器内部错误，请稍后再试"}, 500)
            except (BrokenPipeError, ConnectionResetError):
                pass

    def do_GET(self):
        self._dispatch(self._do_GET)

    def do_POST(self):
        self._dispatch(self._do_POST)

    def _do_GET(self):
        path = urllib.parse.urlparse(self.path).path
        host = (self.headers.get("Host") or "").split(":")[0].lower()
        if (host.endswith(".sslip.io") or host.startswith("sub.")) and not (
                path in ("/healthz", "/favicon.ico", "/favicon.svg")
                or path.startswith("/sub/") or path.startswith("/clash/")):
            return self._send(403, "此入口只允许拉取订阅，请使用 airport 域名登录",
                              "text/plain; charset=utf-8")
        if path == "/healthz":
            return self._json({"status": "ok"})
        if path in ("/favicon.ico", "/favicon.svg"):
            return self._send(200, FAVICON_SVG, "image/svg+xml",
                              {"Cache-Control": "public, max-age=86400"})
        with _lock:
            data = load_data()
        if path.startswith("/sub/") or path.startswith("/clash/"):
            host = (self.headers.get("Host") or "").split(":")[0].lower()
            if host.startswith("airport.") or (re.fullmatch(r"[0-9.]+", host or "") and not TEST_MODE):
                return self._send(403, "请使用订阅入口拉取订阅", "text/plain; charset=utf-8")
            kind, _, token = path[1:].partition("/")
            owner = None
            for candidate in data["users"].values():
                if hmac.compare_digest(token, candidate["token"]):
                    owner = candidate
                    break
            if owner is None or owner.get("banned"):
                return self._send(404, "not found", "text/plain")
            threading.Thread(target=maybe_auto_refresh, daemon=True).start()
            region = ip_region(self._client_ip())
            uris, proxies, traffic, _removed = merged_nodes(
                owner, shared_subscriptions(data, owner), region)
            userinfo = "; ".join(f"{k}={traffic[k]}" for k in
                                 ("upload", "download", "total", "expire") if traffic[k])
            headers = {"profile-update-interval": "2",
                       "profile-title": "base64:" + base64.b64encode("subhub".encode()).decode(),
                       "Content-Disposition": 'attachment; filename="subhub.%s"'
                       % ("yaml" if kind == "clash" else "txt")}
            if userinfo:
                headers["subscription-userinfo"] = userinfo
            if kind == "sub":
                body = base64.b64encode("\n".join(uris).encode()).decode()
                with _lock:
                    fresh = load_data()
                    for candidate in fresh["users"].values():
                        if hmac.compare_digest(token, candidate["token"]):
                            add_usage(candidate, len(body.encode()))
                            save_data(fresh)
                            break
                return self._send(200, body, "text/plain; charset=utf-8", headers)
            if yaml is None:
                return self._send(500, "PyYAML missing", "text/plain")
            # Clash: user fastest setting controls main group only;
            # AI/media groups are server-controlled top 15 from full pool.
            _owner_all = dict(owner)
            _owner_all["fastest"] = 0
            _uris_all, proxies, _traffic_all, _removed_all = merged_nodes(
                _owner_all, shared_subscriptions(data, owner), region)
            health_all = {}
            for _sub in owner["subs"] + shared_subscriptions(data, owner):
                health_all.update(_sub.get("health") or {})
            def _group_score(proxy):
                entry = health_all.get(f"{proxy.get('server')}:{proxy.get('port')}")
                if not entry or not entry.get("ok") or entry.get("ms") is None:
                    return 10 ** 9
                factor = 1.0
                pname = str(proxy.get("name", ""))
                if is_cdn_entry(entry, pname):
                    factor = 30.0
                elif any(k in pname for k in ("家宽", "住宅", "原生", "residential", "ISP")):
                    factor = 0.4
                elif any(k in pname for k in ("专线", "IEPL", "IPLC", "中转")):
                    factor = 0.7
                return entry["ms"] * factor * region_factor(region, pname)
            ranked = sorted(proxies, key=_group_score)
            top15 = [p["name"] for p in ranked[:15]]

            def _raw_latency(proxy):
                entry = health_all.get(f"{proxy.get('server')}:{proxy.get('port')}")
                if not entry or not entry.get("ok") or entry.get("ms") is None:
                    return (1, 10 ** 9)
                return (1 if is_cdn_entry(entry, proxy.get("name", "")) else 0,
                        0,
                        entry["ms"])

            main_ranked = sorted(proxies, key=_raw_latency)
            fastest = int(owner.get("fastest", 0) or 0)
            main_names = ([p["name"] for p in main_ranked[:fastest]] if fastest > 0
                          else [p["name"] for p in main_ranked])
            keep = set(main_names) | set(top15)
            proxies = [p for p in proxies if p["name"] in keep]
            doc = {"mixed-port": 7890, "allow-lan": False, "mode": "rule",
                   "log-level": "info", "proxies": proxies,
                   "proxy-groups": [
                       {"name": "🚀 节点选择", "type": "select",
                        "proxies": ["♻️ 自动选择", "DIRECT"] + main_names},
                       {"name": "♻️ 自动选择", "type": "url-test",
                        "url": "http://www.gstatic.com/generate_204",
                        "interval": 300, "proxies": main_names or ["DIRECT"]},
                       {"name": "🤖 AI 服务", "type": "select",
                        "proxies": top15 or ["DIRECT"]},
                       {"name": "📺 流媒体", "type": "select",
                        "proxies": top15 or ["DIRECT"]}],
                   "rule-providers": {
                       "block-porn": {
                           "type": "http", "behavior": "domain", "format": "mrs",
                           "url": "https://raw.githubusercontent.com/MetaCubeX/meta-rules-dat/meta/geo/geosite/category-porn.mrs",
                           "path": "./ruleset/block-porn.mrs", "interval": 86400},
                       "direct-cn": {
                           "type": "http", "behavior": "domain", "format": "mrs",
                           "url": "https://raw.githubusercontent.com/MetaCubeX/meta-rules-dat/meta/geo/geosite/cn.mrs",
                           "path": "./ruleset/direct-cn.mrs", "interval": 86400},
                       "ai-openai": {
                           "type": "http", "behavior": "domain", "format": "mrs",
                           "url": "https://raw.githubusercontent.com/MetaCubeX/meta-rules-dat/meta/geo/geosite/openai.mrs",
                           "path": "./ruleset/ai-openai.mrs", "interval": 86400},
                       "ai-anthropic": {
                           "type": "http", "behavior": "domain", "format": "mrs",
                           "url": "https://raw.githubusercontent.com/MetaCubeX/meta-rules-dat/meta/geo/geosite/anthropic.mrs",
                           "path": "./ruleset/ai-anthropic.mrs", "interval": 86400},
                       "ai-gemini": {
                           "type": "http", "behavior": "domain", "format": "mrs",
                           "url": "https://raw.githubusercontent.com/MetaCubeX/meta-rules-dat/meta/geo/geosite/google-gemini.mrs",
                           "path": "./ruleset/ai-gemini.mrs", "interval": 86400},
                       "media": {
                           "type": "http", "behavior": "domain", "format": "mrs",
                           "url": "https://raw.githubusercontent.com/MetaCubeX/meta-rules-dat/meta/geo/geosite/category-media.mrs",
                           "path": "./ruleset/media.mrs", "interval": 86400},
                       "block-falungong": {
                           "type": "http", "behavior": "domain", "format": "mrs",
                           "url": "https://raw.githubusercontent.com/MetaCubeX/meta-rules-dat/meta/geo/geosite/falungong.mrs",
                           "path": "./ruleset/block-falungong.mrs", "interval": 86400}},
                   "rules": [
                       "DOMAIN-SUFFIX,example.org,DIRECT",
                       "DOMAIN-SUFFIX,example.com,DIRECT",
                       "IP-CIDR,203.0.113.10/32,DIRECT,no-resolve",
                       "DOMAIN-SUFFIX,gov,REJECT",
                       "DOMAIN-SUFFIX,gov.cn,REJECT",
                       "RULE-SET,direct-cn,DIRECT",
                       "DOMAIN-SUFFIX,cn,DIRECT",
                       "RULE-SET,block-porn,REJECT",
                       "RULE-SET,block-falungong,REJECT",
                       "DOMAIN-KEYWORD,falun,REJECT",
                       "DOMAIN-KEYWORD,minghui,REJECT",
                       "DOMAIN-KEYWORD,epochimes,REJECT",
                       "DOMAIN-KEYWORD,epochtimes,REJECT",
                       "DOMAIN-KEYWORD,ntdtv,REJECT",
                       "DOMAIN-SUFFIX,rfa.org,REJECT",
                       "DOMAIN-SUFFIX,voachinese.com,REJECT",
                       "DOMAIN-SUFFIX,boxun.com,REJECT",
                       "DOMAIN-SUFFIX,secretchina.com,REJECT",
                       "DOMAIN-SUFFIX,soundofhope.org,REJECT",
                       "DOMAIN-SUFFIX,zhengjian.org,REJECT",
                       "DOMAIN-SUFFIX,dongtaiwang.com,REJECT",
                       "DOMAIN-SUFFIX,renminbao.com,REJECT",
                       "DOMAIN-SUFFIX,quitccp.com,REJECT",
                       "RULE-SET,ai-openai,🤖 AI 服务",
                       "RULE-SET,ai-anthropic,🤖 AI 服务",
                       "RULE-SET,ai-gemini,🤖 AI 服务",
                       "DOMAIN-KEYWORD,chatgpt,🤖 AI 服务",
                       "DOMAIN-KEYWORD,claude,🤖 AI 服务",
                       "RULE-SET,media,📺 流媒体",
                       "MATCH,🚀 节点选择"]}
            body = yaml.safe_dump(doc, allow_unicode=True, sort_keys=False)
            with _lock:
                fresh = load_data()
                for candidate in fresh["users"].values():
                    if hmac.compare_digest(token, candidate["token"]):
                        add_usage(candidate, len(body.encode()))
                        save_data(fresh)
                        break
            return self._send(200, body, "text/yaml; charset=utf-8", headers)
        if path in ("/", "/login", "/register"):
            username = self._session_user(data)
            if username:
                if path in ("/login", "/register"):
                    return self._redirect("/")
                host = (self.headers.get("Host") or "").split(":")[0].lower()
                link_base = "https://sub.example.com"
                return self._send(200, dashboard_html(
                    data, decrypt_username(data["users"][username]),
                    data["users"][username],
                    link_base, self._csrf(data)))
            preauth, preauth_cookie = self._preauth_set_cookie(data)
            if path == "/register":
                if not data.get("registration_open", True):
                    return self._send(200, LOGIN_HTML.format(
                        css=PAGE_CSS, preauth=preauth, pw_js=PW_JS,
                        twofa_display="none",
                        error='<div class="err" style="margin:8px 0">注册已关闭</div>',
                        register_link=""),
                        headers={"Set-Cookie": preauth_cookie})
                errors = {
                    "register_failed": "注册失败，请换个用户名或稍后再试",
                    "invalid": "用户名需为 3-20 位字母/数字/下划线",
                    "short": "密码至少 8 位",
                    "weak": "密码太常见或太弱，请换一个更复杂的密码",
                    "mismatch": "两次输入的密码不一致",
                    "ratelimit": "注册太频繁，请 1 小时后再试",
                    "agree": "请先阅读并勾选同意免责声明与使用约定",
                    "csrf": "页面已过期，请刷新后重试",
                }
                error = ""
                for key, text in errors.items():
                    if f"error={key}" in self.path:
                        error = f'<div class="err" style="margin:8px 0">{text}</div>'
                return self._send(200, REGISTER_HTML.format(
                    css=PAGE_CSS, error=error, preauth=preauth, pw_js=PW_JS),
                    headers={"Set-Cookie": preauth_cookie})
            error = ""
            if "error=1" in self.path:
                error = '<div class="err" style="margin:8px 0">用户名或密码不对</div>'
            if "error=locked" in self.path:
                error = '<div class="err" style="margin:8px 0">失败次数太多，请 10 分钟后再试</div>'
            if "error=csrf" in self.path:
                error = '<div class="err" style="margin:8px 0">页面已过期，请刷新后重试</div>'
            if "error=2fa_expired" in self.path:
                error = '<div class="err" style="margin:8px 0">两步验证已过期，请重新登录</div>'
            if "error=2fa" in self.path and "error=2fa_expired" not in self.path:
                error = '<div class="err" style="margin:8px 0">验证码不对，请重试</div>'
            register_link = ('<div class="meta" style="margin-top:12px">没有账号？'
                             '<a href="/register" style="color:#7dd3fc">注册</a></div>'
                             if data.get("registration_open", True) else "")
            # Valid pending-2FA cookie: show the code form straight away.
            twofa_display = ("block" if self._verify_pending_2fa(data)
                             else "none")
            return self._send(200, LOGIN_HTML.format(
                css=PAGE_CSS, error=error, register_link=register_link,
                preauth=preauth, pw_js=PW_JS, twofa_display=twofa_display),
                headers={"Set-Cookie": preauth_cookie})
        return self._send(404, "not found", "text/plain")

    def _do_POST(self):
        path = urllib.parse.urlparse(self.path).path
        host = (self.headers.get("Host") or "").split(":")[0].lower()
        if host.endswith(".sslip.io") or host.startswith("sub."):
            return self._send(403, "此入口只允许拉取订阅，请使用 airport 域名登录",
                              "text/plain; charset=utf-8")
        raw = self._read_body()
        with _lock:
            data = load_data()
        if path == "/login":
            form = self._parse_form(raw)
            if not self._check_preauth(data, form):
                if self.headers.get("X-SubHub-Login") == "1":
                    return self._json({"ok": False, "error": "csrf"})
                return self._redirect("/login?error=csrf")
            ip = self._client_ip()
            now = time.time()
            _prune_rate_dict(_login_fails, 600, now)
            _prune_rate_dict(_register_hits, 3600, now)
            fails = _login_fails.get(ip, [])
            if len(fails) >= 10 and not TEST_MODE:
                if self.headers.get("X-SubHub-Login") == "1":
                    return self._json({"ok": False, "error": "locked"})
                return self._redirect("/login?error=locked")
            fetch_login = self.headers.get("X-SubHub-Login") == "1"
            if form.get("step") == "2fa":
                # Second step: pending cookie proves the password step.
                # Failures count toward the login rate limit and produce
                # the same auth-log signal (POST /login ?error=) as a
                # failed password login, so the fail2ban jail covers it.
                pending_index = self._verify_pending_2fa(data)
                if not pending_index:
                    if fetch_login:
                        return self._json({"ok": False,
                                           "error": "2fa_expired"})
                    return self._redirect("/login?error=2fa_expired")
                token_key = _session_token_hash(self._pending_2fa_cookie())
                with _2fa_lock:
                    for key in list(_2fa_attempts):
                        if _2fa_attempts[key][1] <= now:
                            del _2fa_attempts[key]
                    attempts = _2fa_attempts.get(token_key, [0, now + TOTP_LOGIN_TTL_SECONDS])
                code = str(form.get("code", ""))[:32]
                with _lock:
                    fresh = load_data()
                    pending_user = fresh["users"].get(pending_index)
                    verified = bool(pending_user) and \
                        verify_totp_or_recovery(pending_user, code)
                    if verified:
                        save_data(fresh)  # persist replay/recovery state
                if verified and attempts[0] < TOTP_LOGIN_MAX_ATTEMPTS:
                    with _2fa_lock:
                        _2fa_attempts.pop(token_key, None)
                    _login_fails.pop(ip, None)
                    data = load_data()
                    cookie = self._make_session(data, pending_index)
                    headers = {"Set-Cookie": cookie}
                    if fetch_login:
                        return self._send(
                            200, json.dumps({"ok": True}),
                            "application/json; charset=utf-8", headers)
                    return self._redirect("/", headers)
                attempts[0] += 1
                with _2fa_lock:
                    if attempts[0] >= TOTP_LOGIN_MAX_ATTEMPTS:
                        _2fa_attempts.pop(token_key, None)
                    else:
                        _2fa_attempts[token_key] = attempts
                fails.append(now)
                _login_fails[ip] = fails
                _prune_rate_dict(_login_fails, 600, now)
                time.sleep(1)
                if attempts[0] >= TOTP_LOGIN_MAX_ATTEMPTS:
                    if fetch_login:
                        return self._json({"ok": False,
                                           "error": "2fa_expired"})
                    return self._redirect("/login?error=2fa_expired")
                if fetch_login:
                    return self._json({"ok": False, "error": "2fa"})
                return self._redirect("/login?error=2fa")
            username = str(form.get("username", "")).strip().lower()
            password = str(form.get("password", ""))
            index = user_index(data, username)
            user = data["users"].get(index)
            ok = False
            if form.get("pw_alg") == CLIENT_PW_ALG:
                # Browser pre-hash (PBKDF2-SHA512) + server PBKDF2-SHA256.
                if not valid_client_prehash(password):
                    verify_password_dummy(password)
                elif user and is_client_hash(user["password_hash"]):
                    ok = verify_password(password, user["password_hash"])
                elif "pw_legacy_plain" in form:
                    # One-time migration resubmit (plaintext over TLS):
                    # verify legacy hash, then upgrade to client format.
                    plain = str(form.get("pw_legacy_plain", ""))[:1024]
                    if user and not is_client_hash(user["password_hash"]) \
                            and verify_password(plain, user["password_hash"]):
                        with _lock:
                            fresh = load_data()
                            if index in fresh["users"]:
                                fresh["users"][index]["password_hash"] = \
                                    hash_password(password, client=True)
                                save_data(fresh)
                        data = load_data()
                        ok = True
                    else:
                        verify_password_dummy(plain)
                else:
                    # Legacy account (or nonexistent user — same shape,
                    # no enumeration leak): ask client to resubmit once.
                    verify_password_dummy(password)
                    if fetch_login:
                        return self._json({"ok": False, "need_legacy": True})
                    return self._redirect("/login?error=1")
            elif user and is_client_hash(user["password_hash"]):
                verify_password_dummy(password)  # plaintext no longer works
            elif user:
                ok = verify_password(password, user["password_hash"])
            else:
                verify_password_dummy(password)  # equalize timing
            if ok:
                data = load_data()
                user = data["users"].get(index)
                if user and user.get("banned"):
                    reason = str((user.get("banned") or {}).get("reason", ""))[:200]
                    if fetch_login:
                        return self._json({"ok": False, "error": "banned",
                                           "reason": reason})
                    return self._redirect("/login?error=banned")
                if user and user_totp_enabled(user):
                    # Password OK but 2FA pending: no full session yet.
                    _token, pending_cookie = self._make_pending_2fa(data, index)
                    if fetch_login:
                        return self._send(
                            200, json.dumps({"ok": False, "need_2fa": True}),
                            "application/json; charset=utf-8",
                            {"Set-Cookie": pending_cookie})
                    return self._redirect("/login",
                                          {"Set-Cookie": pending_cookie})
                _login_fails.pop(ip, None)
                cookie = self._make_session(data, index)
                if fetch_login:
                    return self._send(
                        200, json.dumps({"ok": True}),
                        "application/json; charset=utf-8",
                        {"Set-Cookie": cookie})
                return self._redirect("/", {"Set-Cookie": cookie})
            fails.append(now)
            _login_fails[ip] = fails
            _prune_rate_dict(_login_fails, 600, now)
            time.sleep(1)
            if fetch_login:
                return self._json({"ok": False, "error": "1"})
            return self._redirect("/login?error=1")
        if path == "/register":
            if not data.get("registration_open", True):
                return self._redirect("/login")
            form = self._parse_form(raw)
            if not self._check_preauth(data, form):
                return self._redirect("/register?error=csrf")
            ip = self._client_ip()
            now = time.time()
            _prune_rate_dict(_login_fails, 600, now)
            _prune_rate_dict(_register_hits, 3600, now)
            hits = _register_hits.get(ip, [])
            if len(hits) >= 5:
                return self._redirect("/register?error=ratelimit")
            hits.append(now)  # failed attempts count too
            _register_hits[ip] = hits
            _prune_rate_dict(_register_hits, 3600, now)
            username = str(form.get("username", "")).strip().lower()
            password = str(form.get("password", ""))
            client_pw = form.get("pw_alg") == CLIENT_PW_ALG
            if not re.fullmatch(r"[a-z0-9_]{3,20}", username):
                return self._redirect("/register?error=invalid")
            if client_pw:
                # Server never sees plaintext: length/weak checks were
                # done client-side (UX only, not a security boundary).
                if not valid_client_prehash(password):
                    return self._redirect("/register?error=invalid")
            elif len(password) < 8:
                return self._redirect("/register?error=short")
            if password != str(form.get("password2", "")):
                return self._redirect("/register?error=mismatch")
            if form.get("agree") != "1":
                return self._redirect("/register?error=agree")
            if not client_pw and is_weak_password(password, username):
                return self._redirect("/register?error=weak")
            # Hash/encrypt outside the lock; also equalizes the timing of
            # the duplicate-username path below (no enumeration oracle).
            password_hash = hash_password(password, client=client_pw)
            username_enc = encrypt_username(username)
            with _lock:
                data = load_data()
                if not data.get("registration_open", True):
                    return self._redirect("/login")
                index = user_index(data, username)
                if index in data["users"]:
                    return self._redirect("/register?error=register_failed")
                data["users"][index] = {
                    "username_enc": username_enc,
                    "password_hash": password_hash,
                    "token": secrets.token_urlsafe(24),
                    "prefix": True, "clean": True, "subs": [],
                    "use_shared": form.get("use_shared") == "1",
                    "admin": False, "created": int(now), "session_ver": 1,
                    "reg_ip": ip, "agreed_terms": int(now),
                }
                save_data(data)
            return self._redirect("/", {"Set-Cookie": self._make_session(data, index)})
        session_index = self._session_user(data)
        if not session_index:
            return self._json({"ok": False, "error": "未登录"}, 401)
        if path == "/logout":
            form = self._parse_form(raw)
            if not self._check_csrf(data, form.get("csrf", "")):
                return self._redirect("/login")
            token = self._session_cookie() or ""
            try:
                expiry = int(token.split(".", 1)[0])
            except (ValueError, IndexError):
                expiry = int(time.time()) + 7 * 86400
            with _lock:
                fresh = load_data()
                revoked = _prune_revoked_sessions(fresh)
                revoked[_session_token_hash(token)] = expiry
                _prune_revoked_sessions(fresh)
                save_data(fresh)
            return self._redirect("/login", {
                "Set-Cookie": "subhub_session=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0"})
        if not path.startswith("/api/"):
            return self._send(404, "not found", "text/plain")
        if not self._check_csrf(data, self.headers.get("X-CSRF", "")):
            return self._json({"ok": False, "error": "CSRF 校验失败，请刷新页面"}, 403)
        if raw.strip():
            try:
                payload = json.loads(raw)
            except Exception:
                raise _HttpError(400, "JSON 格式不合法")
        else:
            payload = {}
        if not isinstance(payload, dict):
            raise _HttpError(400, "JSON 必须是对象")
        action = path[len("/api/"):]

        def req_str(key, max_len):
            value = payload.get(key)
            if not isinstance(value, str) or len(value) > max_len:
                raise _HttpError(400, f"字段 {key} 不合法")
            return value

        def req_bool(key):
            value = payload.get(key)
            if not isinstance(value, bool):
                raise _HttpError(400, f"字段 {key} 不合法")
            return value

        def claim_health_slot():
            """Atomically enforce+record the manual health-check cooldown.

            Returns seconds to wait (>0, slot not claimed) or 0 (claimed).
            """
            with _health_lock:
                now = time.time()
                wait = HEALTH_COOLDOWN_SECONDS - (now - _health_last.get(session_index, 0))
                if wait > 0:
                    return wait
                _health_last[session_index] = now
                if len(_health_last) > RATE_DICT_CAP:
                    cutoff = now - HEALTH_COOLDOWN_SECONDS
                    for key in [k for k, v in _health_last.items() if v < cutoff]:
                        del _health_last[key]
                return 0

        def health_cooldown_wait():
            with _health_lock:
                return HEALTH_COOLDOWN_SECONDS - (
                    time.time() - _health_last.get(session_index, 0))

        def cooldown_response(wait):
            return self._json(
                {"ok": False,
                 "error": f"可用性检测太频繁，请 {int(wait) + 1} 秒后再试"}, 429)

        def abuse_gate(user):
            """Non-admin fetch cooldown. Returns error response or None.

            Caller must hold _lock and persist (save_data) after a pass
            so concurrent requests observe last_fetch.
            """
            if not user.get("admin") and time.time() - user.get("last_fetch", 0) < 30:
                return self._json({"ok": False, "error": "操作太频繁，请 30 秒后再试"})
            if not user.get("admin"):
                user["last_fetch"] = int(time.time())
            return None

        # ---- actions with network I/O: snapshot under lock, fetch/probe
        # ---- outside the lock, merge back under lock.
        if action == "add":
            name = req_str("name", 200).strip()[:40]
            url = req_str("url", 8192).strip()
            shared = payload.get("shared", False)
            if not isinstance(shared, bool):
                raise _HttpError(400, "字段 shared 不合法")
            if not name or not url:
                return self._json({"ok": False, "error": "名称和链接都要填"})
            parsed = urllib.parse.urlparse(url)
            if parsed.scheme not in ("http", "https") or not parsed.hostname:
                return self._json({"ok": False, "error": "链接必须是 http/https 地址"})
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                cap = 50 if user.get("admin") else 10
                if len(user["subs"]) >= cap:
                    return self._json({"ok": False, "error": f"订阅数量已达上限（{cap} 个）"})
                gate = abuse_gate(user)
                if gate is not None:
                    return gate
                clean = user.get("clean", True)
                save_data(data)
            sub = {"id": secrets.token_hex(6), "name": name,
                   "url_enc": encrypt_url(url),
                   "enabled": True, "created": int(time.time()), "updated": 0,
                   "shared": shared,
                   "uris": [], "proxies": [], "traffic": {}, "error": ""}
            _claim_refresh(sub["id"])
            try:
                refresh_sub(sub, clean)  # network, outside _lock
            finally:
                _release_refresh(sub["id"])
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                if sub["error"] and not sub["uris"] and not sub["proxies"]:
                    save_data(data)
                    return self._json({"ok": False, "error": "拉取失败：" + sub["error"]})
                cap = 50 if user.get("admin") else 10
                if len(user["subs"]) >= cap:
                    return self._json({"ok": False, "error": f"订阅数量已达上限（{cap} 个）"})
                add_usage(user, sub.pop("_fetched_bytes", 0))
                user["subs"].append(sub)
                save_data(data)
            return self._json({"ok": True})

        if action in ("refresh", "check"):
            sub_id = req_str("id", 64)
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                target = next((s for s in user["subs"] if s["id"] == sub_id), None)
                if not target:
                    return self._json({"ok": False, "error": "订阅不存在"})
                if action == "check" and health_cooldown_wait() > 0:
                    return cooldown_response(health_cooldown_wait())
                gate = abuse_gate(user)
                if gate is not None:
                    return gate
                if action == "check":
                    wait = claim_health_slot()
                    if wait > 0:
                        return cooldown_response(wait)
                elif not _claim_refresh(sub_id):
                    return self._json({"ok": False, "error": "正在刷新中，请稍后再试"})
                snapshot = copy.deepcopy(target)
                clean = user.get("clean", True)
                save_data(data)
            if action == "check":
                check_sub_health(snapshot)  # network, outside _lock
            else:
                try:
                    refresh_sub(snapshot, clean)  # network, outside _lock
                finally:
                    _release_refresh(sub_id)
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                target = next((s for s in user["subs"] if s["id"] == sub_id), None)
                if target is None:
                    return self._json({"ok": False, "error": "订阅不存在"})
                if action == "check":
                    target["health"] = snapshot.get("health", {})
                    target["health_checked"] = snapshot.get("health_checked", 0)
                else:
                    _merge_refresh_result(target, snapshot)
                    add_usage(user, snapshot.pop("_fetched_bytes", 0))
                save_data(data)
                if action == "refresh" and target.get("error"):
                    return self._json(
                        {"ok": False, "error": "刷新失败：" + target["error"]})
            return self._json({"ok": True})

        if action in ("refresh-all", "check-all"):
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                if action == "check-all" and health_cooldown_wait() > 0:
                    return cooldown_response(health_cooldown_wait())
                gate = abuse_gate(user)
                if gate is not None:
                    return gate
                if action == "check-all":
                    wait = claim_health_slot()
                    if wait > 0:
                        return cooldown_response(wait)
                snapshots = copy.deepcopy(user["subs"])
                clean = user.get("clean", True)
                save_data(data)
            if action == "check-all":
                for snapshot in snapshots:
                    check_sub_health(snapshot)  # network, outside _lock
            else:
                claimed = []
                try:
                    for snapshot in snapshots:
                        if not _claim_refresh(snapshot["id"]):
                            snapshot["_skipped"] = True
                            continue
                        claimed.append(snapshot["id"])
                        refresh_sub(snapshot, clean)  # network, outside _lock
                finally:
                    for sid in claimed:
                        _release_refresh(sid)
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                by_id = {s["id"]: s for s in user["subs"]}
                for snapshot in snapshots:
                    target = by_id.get(snapshot["id"])
                    if target is None or snapshot.pop("_skipped", False):
                        continue  # deleted (or auto-refreshing) meanwhile
                    if action == "check-all":
                        target["health"] = snapshot.get("health", {})
                        target["health_checked"] = snapshot.get("health_checked", 0)
                    else:
                        _merge_refresh_result(target, snapshot)
                        add_usage(user, snapshot.pop("_fetched_bytes", 0))
                save_data(data)
            return self._json({"ok": True})

        if action == "clean":
            clean_value = req_bool("clean")
            if not clean_value:
                with _lock:
                    data = load_data()
                    user = data["users"].get(session_index)
                    if not user:
                        return self._json({"ok": False, "error": "未登录"}, 401)
                    user["clean"] = False
                    save_data(data)
                return self._json({"ok": True})
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                snapshots = copy.deepcopy(user["subs"])
            if snapshots:
                wait = claim_health_slot()
                if wait > 0:
                    return cooldown_response(wait)
                for snapshot in snapshots:
                    check_sub_health(snapshot)  # network, outside _lock
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                user["clean"] = True
                by_id = {s["id"]: s for s in user["subs"]}
                for snapshot in snapshots:
                    target = by_id.get(snapshot["id"])
                    if target is not None:
                        target["health"] = snapshot.get("health", {})
                        target["health_checked"] = snapshot.get("health_checked", 0)
                save_data(data)
            return self._json({"ok": True})

        if action == "fastest":
            count = payload.get("count")
            if isinstance(count, bool) or not isinstance(count, int) \
                    or count not in (0, 10, 15, 20, 30, 50, 100):
                raise _HttpError(400, "数量不合法")
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                snapshots = copy.deepcopy(user["subs"])
                needs_probe = count > 0 and any(
                    not s.get("health") for s in snapshots)
                if not needs_probe:
                    user["fastest"] = count
                    save_data(data)
                    return self._json({"ok": True})
            wait = claim_health_slot()
            if wait > 0:
                return cooldown_response(wait)
            for snapshot in snapshots:
                check_sub_health(snapshot)  # network, outside _lock
            with _lock:
                data = load_data()
                user = data["users"].get(session_index)
                if not user:
                    return self._json({"ok": False, "error": "未登录"}, 401)
                user["fastest"] = count
                by_id = {s["id"]: s for s in user["subs"]}
                for snapshot in snapshots:
                    target = by_id.get(snapshot["id"])
                    if target is not None:
                        target["health"] = snapshot.get("health", {})
                        target["health_checked"] = snapshot.get("health_checked", 0)
                save_data(data)
            return self._json({"ok": True})

        # ---- remaining actions: no network I/O, run under the lock
        with _lock:
            data = load_data()
            user = data["users"].get(session_index)
            if not user:
                return self._json({"ok": False, "error": "未登录"}, 401)
            if action in ("toggle", "delete", "toggle-share"):
                sub_id = req_str("id", 64)
                target = next((s for s in user["subs"] if s["id"] == sub_id), None)
                if not target:
                    return self._json({"ok": False, "error": "订阅不存在"})
                if action == "toggle-share":
                    target["shared"] = not target.get("shared", bool(user.get("admin")))
                elif action == "toggle":
                    target["enabled"] = not target.get("enabled", True)
                else:
                    user["subs"] = [s for s in user["subs"] if s["id"] != target["id"]]
            elif action == "prefix":
                user["prefix"] = req_bool("prefix")
            elif action == "use-shared":
                user["use_shared"] = req_bool("use")
            elif action == "regen-token":
                user["token"] = secrets.token_urlsafe(24)
            elif action == "registration":
                if not user.get("admin"):
                    return self._json({"ok": False, "error": "无权限"}, 403)
                data["registration_open"] = req_bool("open")
            elif action == "announcement":
                if not user.get("admin"):
                    return self._json({"ok": False, "error": "无权限"}, 403)
                text = req_str("text", 10000).strip()[:2000]
                data["announcement"] = (
                    {"text": text, "updated": int(time.time())} if text else {})
            elif action == "delete-user":
                if not user.get("admin"):
                    return self._json({"ok": False, "error": "无权限"}, 403)
                victim = user_index(
                    data, req_str("username", 64).strip().lower())
                if victim == session_index or victim not in data["users"] \
                        or data["users"][victim].get("admin"):
                    return self._json({"ok": False, "error": "不能删除该用户"})
                del data["users"][victim]
            elif action == "create-user":
                if not user.get("admin"):
                    return self._json({"ok": False, "error": "无权限"}, 403)
                new_name = req_str("username", 64).strip().lower()
                if not re.fullmatch(r"[a-z0-9_]{3,20}", new_name):
                    return self._json({"ok": False, "error": "用户名格式不对"})
                new_pw = req_str("password", 1024)
                if not valid_client_prehash(new_pw):
                    return self._json({"ok": False, "error": "密码数据无效，请重试"})
                new_index = user_index(data, new_name)
                if new_index in data["users"]:
                    return self._json({"ok": False, "error": "用户名已存在"})
                data["users"][new_index] = {
                    "username_enc": encrypt_username(new_name),
                    "password_hash": hash_password(new_pw, client=True),
                    "token": secrets.token_urlsafe(24),
                    "prefix": True, "clean": True, "subs": [],
                    "use_shared": False,
                    "admin": False, "created": int(time.time()),
                    "session_ver": 1,
                    "reg_ip": "管理员创建",
                    "created_by": decrypt_username(user),
                }
            elif action in ("ban-user", "unban-user"):
                if not user.get("admin"):
                    return self._json({"ok": False, "error": "无权限"}, 403)
                victim = user_index(
                    data, req_str("username", 64).strip().lower())
                if victim == session_index or victim not in data["users"] \
                        or data["users"][victim].get("admin"):
                    return self._json({"ok": False, "error": "不能操作该用户"})
                if action == "ban-user":
                    data["users"][victim]["banned"] = {
                        "reason": req_str("reason", 200).strip()[:200],
                        "at": int(time.time()),
                        "by": decrypt_username(user),
                    }
                    data["users"][victim]["session_ver"] = \
                        int(data["users"][victim].get("session_ver", 1)) + 1
                else:
                    data["users"][victim].pop("banned", None)
            elif action == "totp-setup":
                if user_totp_enabled(user):
                    return self._json({"ok": False, "error": "两步验证已开启"})
                secret = totp_new_secret()
                user["totp_pending"] = {
                    "secret_enc": totp_encrypt_secret(secret),
                    "created": int(time.time()),
                }
                save_data(data)
                otpauth = totp_otpauth_url(decrypt_username(user), secret)
                return self._json({
                    "ok": True, "secret": secret, "otpauth": otpauth,
                    "qr_svg": totp_qr_svg(otpauth)})
            elif action == "totp-enable":
                code = req_str("code", 32)
                pending = user.get("totp_pending") or {}
                if user_totp_enabled(user):
                    return self._json({"ok": False, "error": "两步验证已开启"})
                if not pending.get("secret_enc") or \
                        time.time() - int(pending.get("created", 0)) \
                        > TOTP_PENDING_TTL_SECONDS:
                    user.pop("totp_pending", None)
                    save_data(data)
                    return self._json({"ok": False,
                                       "error": "设置已过期，请重新点开启"})
                try:
                    secret = totp_decrypt_secret(pending["secret_enc"])
                except Exception:
                    return self._json({"ok": False, "error": "设置失效，请重新点开启"})
                counter = totp_verify(secret, code)
                if counter is None:
                    return self._json({"ok": False, "error": "验证码不对，请重试"})
                plain_codes, records = recovery_new_codes(8)
                user["totp"] = {
                    "secret_enc": pending["secret_enc"],
                    "enabled_at": int(time.time()),
                    "last_counter": counter,
                    "recovery": records,
                }
                user.pop("totp_pending", None)
                save_data(data)
                return self._json({"ok": True,
                                   "recovery_codes": plain_codes})
            elif action == "totp-disable":
                current = req_str("current", 1024)
                code = req_str("code", 32)
                if not user_totp_enabled(user):
                    return self._json({"ok": False, "error": "两步验证未开启"})
                client_pw = payload.get("pw_alg") == CLIENT_PW_ALG
                if client_pw:
                    if not valid_client_prehash(current):
                        return self._json({"ok": False, "error": "字段不合法"}, 400)
                    if is_client_hash(user["password_hash"]):
                        verified = verify_password(current,
                                                   user["password_hash"])
                    elif isinstance(payload.get("current_plain"), str):
                        verified = verify_password(
                            payload["current_plain"][:1024],
                            user["password_hash"])
                    else:
                        return self._json({"ok": False, "need_legacy": True,
                                           "error": "legacy"})
                else:
                    verified = not is_client_hash(user["password_hash"]) and \
                        verify_password(current, user["password_hash"])
                if not verified:
                    return self._json({"ok": False, "error": "当前密码不对"})
                if not verify_totp_or_recovery(user, code):
                    save_data(data)
                    return self._json({"ok": False, "error": "验证码不对，请重试"})
                user.pop("totp", None)
                user.pop("totp_pending", None)
                user["session_ver"] = user.get("session_ver", 1) + 1
                save_data(data)
                return self._send(
                    200, json.dumps({"ok": True}),
                    "application/json; charset=utf-8",
                    {"Set-Cookie": self._make_session(data, session_index)})
            elif action == "totp-recovery":
                code = req_str("code", 32)
                if not user_totp_enabled(user):
                    return self._json({"ok": False, "error": "两步验证未开启"})
                # TOTP code only (a recovery code cannot mint new ones).
                try:
                    secret = totp_decrypt_secret(user["totp"]["secret_enc"])
                except Exception:
                    return self._json({"ok": False, "error": "两步验证数据失效"})
                counter = totp_verify(
                    secret, code,
                    int(user["totp"].get("last_counter", -1)))
                if counter is None:
                    return self._json({"ok": False, "error": "验证码不对，请重试"})
                user["totp"]["last_counter"] = counter
                plain_codes, records = recovery_new_codes(8)
                user["totp"]["recovery"] = records
                save_data(data)
                return self._json({"ok": True,
                                   "recovery_codes": plain_codes})
            elif action == "totp-admin-reset":
                if not user.get("admin"):
                    return self._json({"ok": False, "error": "无权限"}, 403)
                victim = user_index(
                    data, req_str("username", 64).strip().lower())
                if victim not in data["users"]:
                    return self._json({"ok": False, "error": "用户不存在"})
                target = data["users"][victim]
                target.pop("totp", None)
                target.pop("totp_pending", None)
                target["session_ver"] = target.get("session_ver", 1) + 1
                save_data(data)
                print(f"[subhub] admin reset 2FA at {int(time.time())}",
                      flush=True)
                return self._json({"ok": True})
            elif action == "password":
                current = req_str("current", 1024)
                new_pw = req_str("new", 1024)
                client_pw = payload.get("pw_alg") == CLIENT_PW_ALG
                if client_pw:
                    if not (valid_client_prehash(current)
                            and valid_client_prehash(new_pw)):
                        return self._json({"ok": False, "error": "字段不合法"}, 400)
                    if is_client_hash(user["password_hash"]):
                        verified = verify_password(current, user["password_hash"])
                    elif isinstance(payload.get("current_plain"), str):
                        verified = verify_password(
                            payload["current_plain"][:1024], user["password_hash"])
                    else:
                        return self._json({"ok": False, "need_legacy": True,
                                           "error": "legacy"})
                    if not verified:
                        return self._json({"ok": False, "error": "当前密码不对"})
                    # length/weak checked client-side on plaintext
                else:
                    if is_client_hash(user["password_hash"]) or \
                            not verify_password(current, user["password_hash"]):
                        return self._json({"ok": False, "error": "当前密码不对"})
                    if len(new_pw) < 10:
                        return self._json({"ok": False, "error": "新密码至少 10 位"})
                    if is_weak_password(new_pw, decrypt_username(user)):
                        return self._json(
                            {"ok": False, "error": "密码太常见或太弱，请换一个更复杂的密码"})
                user["password_hash"] = hash_password(new_pw, client=client_pw)
                user["session_ver"] = user.get("session_ver", 1) + 1
                save_data(data)
                return self._send(
                    200, json.dumps({"ok": True}),
                    "application/json; charset=utf-8",
                    {"Set-Cookie": self._make_session(data, session_index)})
            else:
                return self._json({"ok": False, "error": "未知操作"}, 404)
            save_data(data)
        return self._json({"ok": True})

def main():
    if not os.path.exists(DATA_FILE):
        raise SystemExit(f"data file missing: {DATA_FILE}")
    with _lock:
        save_data(load_data())  # persist multi-user migration if needed
    import threading
    servers = []
    for addr in ("127.0.0.1", "10.10.0.2"):
        try:
            servers.append(ThreadingHTTPServer((addr, PORT), Handler))
        except OSError as e:
            print(f"bind {addr}:{PORT} failed: {e}", flush=True)
    if not servers:
        raise SystemExit("no listen address available")
    for srv in servers[1:]:
        threading.Thread(target=srv.serve_forever, daemon=True).start()
    print(f"SubHub listening on {[s.server_address for s in servers]}", flush=True)
    servers[0].serve_forever()


if __name__ == "__main__":
    main()
