"""Durable fixed-width state slots for finite models."""

import hashlib
import os
import struct
from contextlib import contextmanager
from pathlib import Path

try:
    import fcntl
except ImportError:
    fcntl = None


_SLOT_SIZE = 64
_RECORD_SIZE = 2 * _SLOT_SIZE
_HEADER = struct.Struct("<QII32s12s")
_CRC = struct.Struct("<I")


def supported():
    return fcntl is not None and all(hasattr(os, name) for name in ("pread", "pwrite", "fsync"))


def path_for(db_path, namespace):
    digest = hashlib.sha256(namespace.encode("utf-8")).hexdigest()[:16]
    return Path(str(db_path) + ".sidecars") / (digest + ".tmreg")


def _width(bits):
    if type(bits) is not int or not 0 <= bits <= 256:
        raise ValueError("arena payload width must be between 0 and 256 bits")
    return (bits + 7) // 8


def _offset(index):
    if type(index) is not int or index < 0:
        raise ValueError("arena slot index must be a nonnegative integer")
    return index * _RECORD_SIZE


def _crc_entry(crc):
    for _ in range(8):
        crc = (crc >> 1) ^ (0x82F63B78 if crc & 1 else 0)
    return crc


_CRC32C_TABLE = tuple(_crc_entry(byte) for byte in range(256))


def _crc32c(data):
    crc = 0xFFFFFFFF
    for byte in data:
        crc = (crc >> 8) ^ _CRC32C_TABLE[(crc ^ byte) & 0xff]
    return crc ^ 0xFFFFFFFF


def _receipt(request):
    if request is None:
        return bytes(12)
    if not isinstance(request, str) or len(request) != 64:
        raise ValueError("arena request must be a SHA-256 hex digest")
    try:
        digest = bytes.fromhex(request)
    except ValueError as exc:
        raise ValueError("arena request must be a SHA-256 hex digest") from exc
    if len(digest) != 32:
        raise ValueError("arena request must be a SHA-256 hex digest")
    return digest[:12]


def _encode(bits, version, payload, request):
    size = _width(bits)
    if type(version) is not int or not 0 <= version < 2**64:
        raise ValueError("arena version must be an unsigned 64-bit integer")
    if not isinstance(payload, bytes) or len(payload) != size or int.from_bytes(payload, "big").bit_length() > bits:
        raise ValueError("arena payload does not match its width")
    body = _HEADER.pack(version, bits, 1, payload.rjust(32, b"\0"), _receipt(request))
    return body + _CRC.pack(_crc32c(body))


def _decode(data, bits):
    if len(data) != _SLOT_SIZE or _crc32c(data[:60]) != _CRC.unpack(data[60:])[0]:
        return None
    version, stored_bits, flags, payload, receipt = _HEADER.unpack(data[:60])
    size = _width(bits)
    if stored_bits != bits or flags != 1 or any(payload[:32 - size]):
        return None
    payload = payload[32 - size:] if size else b""
    if int.from_bytes(payload, "big").bit_length() > bits:
        return None
    return version, payload, receipt


def _write_all(fd, data, offset):
    while data:
        count = os.pwrite(fd, data, offset)
        if count <= 0:
            raise OSError("short arena write")
        data = data[count:]
        offset += count


def sync(fd):
    getattr(os, "fdatasync", os.fsync)(fd)


def _sync_dir(path):
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_DIRECTORY", 0))
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


@contextmanager
def locked(path):
    if not supported():
        raise RuntimeError("register arena requires flock and positional file I/O")
    fd = os.open(path, os.O_RDWR | getattr(os, "O_NOFOLLOW", 0))
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        try:
            yield fd
        finally:
            fcntl.flock(fd, fcntl.LOCK_UN)
    finally:
        os.close(fd)


def initialize(path, index, bits, version, payload, request, *, allow_create=True):
    if not supported():
        raise RuntimeError("register arena requires flock and positional file I/O")
    path = Path(path)
    offset = _offset(index)
    slot = _encode(bits, version, payload, request)
    if allow_create:
        path.parent.mkdir(mode=0o700, exist_ok=True)
        _sync_dir(path.parent.parent)
        flags = os.O_RDWR | os.O_CREAT
    else:
        flags = os.O_RDWR
    fd = os.open(path, flags | getattr(os, "O_NOFOLLOW", 0), 0o600)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        try:
            if os.fstat(fd).st_size < offset:
                raise ValueError("register arena ends before the allocated record")
            _write_all(fd, slot + bytes(_SLOT_SIZE), offset)
            sync(fd)
            _sync_dir(path.parent)
        finally:
            fcntl.flock(fd, fcntl.LOCK_UN)
    finally:
        os.close(fd)


def read_locked(fd, index, bits):
    _width(bits)
    data = os.pread(fd, _RECORD_SIZE, _offset(index))
    if len(data) < _SLOT_SIZE:
        raise ValueError("missing or truncated register arena record")
    slots = [_decode(data[:_SLOT_SIZE], bits), _decode(data[_SLOT_SIZE:], bits)]
    if slots[0] is None and slots[1] is None:
        raise ValueError("no valid register arena slot")
    if slots[0] is not None and slots[1] is not None and slots[0][0] == slots[1][0] and slots[0] != slots[1]:
        raise ValueError("conflicting register arena slots at the same version")
    half = max((i for i in range(2) if slots[i] is not None), key=lambda i: slots[i][0])
    return (half, *slots[half])


def read(path, index, bits):
    if not supported():
        raise RuntimeError("register arena requires flock and positional file I/O")
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    try:
        return read_locked(fd, index, bits)
    finally:
        os.close(fd)


def publish(fd, index, active_half, bits, version, payload, request):
    if type(active_half) is not int or active_half not in (0, 1):
        raise ValueError("active arena half must be 0 or 1")
    if request is None:
        raise ValueError("published arena state requires a request digest")
    slot = _encode(bits, version, payload, request)
    _write_all(fd, slot, _offset(index) + (1 - active_half) * _SLOT_SIZE)
    sync(fd)
