"""Optional conservative filter for packed little-endian binary64 vectors.

The result contains zero-based row offsets. Every candidate must be reranked
with the caller's exact distance and tie rules; None means scan every row.
"""
from __future__ import annotations

from array import array
from functools import lru_cache
import math
import os
from pathlib import Path
import struct
import sys

from .native_build import cache_path

try:
    import ctypes
except ImportError:
    ctypes = None


def supported() -> bool:
    return (ctypes is not None and os.name == "posix" and sys.byteorder == "little" and
            struct.calcsize("d") == 8 and sys.float_info.radix == 2 and
            sys.float_info.mant_dig == 53 and sys.float_info.max_exp == 1024)


def library_path() -> Path:
    source = Path(__file__).parent / "native"
    return cache_path(source, ("metric_scan.c",), "metric_scan.so", prefix="metric-v1-")


def load():
    """Load an explicitly built filter, or return None without compiling."""
    if not supported():
        return None
    try:
        path = library_path()
        stat = path.stat()
    except OSError:
        return None
    return _load_file(path, stat.st_ino, stat.st_mtime_ns)


@lru_cache(maxsize=4)
def _load_file(path, inode, mtime_ns):
    try:
        library = ctypes.CDLL(str(path))
        scan = library.taskmem_metric_filter_v1
        scan.argtypes = [ctypes.c_void_p, ctypes.c_uint64, ctypes.POINTER(ctypes.c_double),
                         ctypes.c_uint32, ctypes.c_double, ctypes.POINTER(ctypes.c_uint64),
                         ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
        scan.restype = ctypes.c_int
    except (OSError, AttributeError):
        return None

    def filter_members(vector_block: memoryview, query: tuple | list | array, cutoff: float):
        try:
            if not isinstance(query, (tuple, list, array)):
                return None
            dim = len(query)
            if not 1 <= dim <= 4096:
                return None
            values = array("d", query)
            if len(values) != dim or not all(math.isfinite(x) for x in values):
                return None
            cutoff = float(cutoff)
            if not math.isfinite(cutoff) or cutoff < 0.0:
                return None
            view = memoryview(vector_block)
            if not view.c_contiguous:
                return None
            size = view.nbytes
            row_size = dim * 8
            if size % row_size or size > sys.maxsize or size > 2**64 - 1:
                return None
            count = size // row_size
            if count > sys.maxsize // 8:
                return None
            if count == 0:
                return []
            packed = (ctypes.c_ubyte * size).from_buffer_copy(view)
            query_buffer = (ctypes.c_double * dim).from_buffer(values)
            output = (ctypes.c_uint64 * count)()
            written = ctypes.c_uint64()
            ok = scan(packed, size, query_buffer, dim, cutoff, output, count, ctypes.byref(written))
            if ok != 1 or written.value >= count:
                return None
            return output[:written.value]
        except (TypeError, ValueError, OverflowError, BufferError, MemoryError):
            return None

    return filter_members
