"""Build and invoke the optional native Lean binary and multi-symbol register kernels.

``push(payload, width, bit)`` stores the newest bit at bit zero and truncates
to ``width`` bits, including width zero. ``midpoint(payload, count)`` reads
the low ``count`` bits newest first, pads missing high bits with zero, and
returns the exact midpoint for rho = 1/2 as a reduced Fraction. Inputs and
counts are limited to 4096 bits. ``midpoint_rational`` supports 0 < p < q,
with q at most 2048 bits and count * q.bit_length() at most 12000. ``read_bits``
reads a bounded list of sparse bit positions. Word operations encode a bounded
list of alphabet symbols in a single natural number. No operation builds an executable.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import subprocess


from . import native_build
from .theory_numbers import shorter_word_count


SOURCE = Path(__file__).with_name("bounded")
INPUTS = ("lean-toolchain", "lakefile.toml", "Bounded.lean", "WordPacking.lean")
MAX_BITS = 4096


def executable() -> Path:
    return native_build.cache_path(SOURCE, INPUTS, "bounded", "bounded-")


def build() -> Path:
    return native_build.build_project(SOURCE, INPUTS, "bounded", executable())


def _natural(value: int, name: str, maximum: int) -> int:
    if type(value) is not int or not 0 <= value <= maximum:
        raise ValueError(f"{name} must be an integer between 0 and {maximum}")
    return value


def _call(*args: object) -> list[str]:
    binary = executable()
    if not binary.is_file():
        raise ValueError("Bounded engine is not built; call bounded_engine.build() explicitly")
    try:
        result = subprocess.run([str(binary), *(str(arg) for arg in args)],
                                capture_output=True, text=True, timeout=30)
    except subprocess.TimeoutExpired as exc:
        raise OSError("The bounded engine timed out") from exc
    if result.returncode:
        raise OSError("The bounded engine rejected the request")
    return result.stdout.split()


def _word_capacity(symbols, length, payload):
    if type(symbols) is not int or symbols < 2:
        raise ValueError("a word register needs an alphabet of at least two symbols")
    _natural(length, "length", MAX_BITS)
    if (length + 1) * symbols.bit_length() > 12000:
        raise ValueError("word register exceeds integer bit limit")
    capacity = shorter_word_count(symbols, length + 1)
    _natural(payload, "payload", capacity - 1)
    return capacity


def word_push(symbols, length, payload, symbol):
    capacity = _word_capacity(symbols, length, payload)
    _natural(symbol, "symbol", symbols - 1)
    fields = _call("word-push", symbols, length, payload, symbol)
    try:
        result, = fields
        return _natural(int(result), "result", capacity - 1)
    except ValueError as exc:
        raise OSError("Invalid word register update from the bounded engine") from exc


def word_read(symbols, length, payload, age, count):
    _word_capacity(symbols, length, payload)
    _natural(age, "age", length)
    _natural(count, "count", length - age)
    fields = _call("word-read", symbols, length, payload, age, count)
    try:
        size = len(fields)
        if (size > count or (size and payload < shorter_word_count(symbols, age + size))
                or (size < count and payload >= shorter_word_count(symbols, age + size + 1))):
            raise ValueError
        return [_natural(int(s), "symbol", symbols - 1) for s in fields]
    except ValueError as exc:
        raise OSError("Invalid word register readout from the bounded engine") from exc


def push(payload: int, width: int, bit: int) -> int:
    width = _natural(width, "width", MAX_BITS)
    payload = _natural(payload, "payload", (1 << width) - 1)
    bit = _natural(bit, "bit", 1)
    output = _call("push", payload, width, bit)
    try:
        if len(output) != 1:
            raise ValueError
        return _natural(int(output[0]), "result", (1 << width) - 1)
    except ValueError as exc:
        raise OSError("Invalid bounded engine push result") from exc


def midpoint(payload: int, count: int) -> Fraction:
    count = _natural(count, "count", MAX_BITS)
    payload = _natural(payload, "payload", (1 << MAX_BITS) - 1)
    output = _call("midpoint", payload, count)
    try:
        if len(output) != 2:
            raise ValueError
        numerator, denominator = map(int, output)
        if denominator != 1 << (count + 1) or not 0 < numerator < denominator:
            raise ValueError
        return Fraction(numerator, denominator)
    except ValueError as exc:
        raise OSError("Invalid bounded engine midpoint result") from exc


MAX_RATIONAL_BITS = 2048
MAX_RATIONAL_WORK_BITS = 12000


def midpoint_rational(payload: int, count: int, numerator: int, denominator: int, *, offset: int = 0) -> Fraction:
    """Read count bits from offset and evaluate the p/q cylinder midpoint."""
    payload = _natural(payload, "payload", (1 << MAX_BITS) - 1)
    count = _natural(count, "count", MAX_BITS)
    offset = _natural(offset, "offset", MAX_BITS)
    denominator = _natural(denominator, "denominator", (1 << MAX_RATIONAL_BITS) - 1)
    numerator = _natural(numerator, "numerator", denominator - 1)
    if numerator == 0 or count * denominator.bit_length() > MAX_RATIONAL_WORK_BITS:
        raise ValueError("rho must be positive and rational midpoint work must fit the bit limit")
    output = _call("midpoint-rational", payload, count, numerator, denominator, offset)
    try:
        if len(output) != 2:
            raise ValueError
        result, result_denominator = map(int, output)
        if result_denominator != 2 * denominator ** count or not 0 < result < result_denominator:
            raise ValueError
        return Fraction(result, result_denominator)
    except ValueError as exc:
        raise OSError("Invalid bounded engine rational midpoint result") from exc


def read_bits(payload: int, positions: list[int]) -> list[int]:
    """Read packed bit positions in the given order, retaining duplicates."""
    payload = _natural(payload, "payload", (1 << MAX_BITS) - 1)
    if not isinstance(positions, list) or len(positions) > MAX_BITS:
        raise ValueError("positions must be a list of at most 4096 indices")
    indices = [_natural(i, "position", MAX_BITS - 1) for i in positions]
    output = _call("read", payload, *indices)
    if len(output) != len(indices) or any(bit not in ("0", "1") for bit in output):
        raise OSError("Invalid bounded engine read result")
    return [int(bit) for bit in output]
