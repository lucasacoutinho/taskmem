"""Checked JSON inputs and exact arithmetic for finite theory models."""
from fractions import Fraction
import re


def shorter_word_count(symbols, length):
    """Number of words of length strictly below length over an alphabet of size at least two."""
    return (symbols**length - 1) // (symbols - 1)


def integer(value, name, minimum=0, maximum=100_000):
    if type(value) is not int or not minimum <= value <= maximum:
        raise ValueError(f"{name} must be an integer in [{minimum}, {maximum}]")
    return value


def rational(value, name, max_chars=256, max_int_bits=2048):
    if type(value) is int and value.bit_length() <= max_int_bits:
        return Fraction(value)
    if isinstance(value, str) and len(value) <= max_chars and re.fullmatch(r"[+-]?(?:[0-9]+(?:/[0-9]+|\.[0-9]+)?|\.[0-9]+)", value, re.ASCII):
        try:
            return Fraction(value)
        except ZeroDivisionError:
            pass
    raise ValueError(f"{name} must be an integer or a finite decimal or fraction string")


def array(value, name, maximum=4096, minimum=1):
    if not isinstance(value, list) or not minimum <= len(value) <= maximum:
        raise ValueError(f"{name} must be an array with {minimum} to {maximum} entries")
    return value


def vector(value, name, maximum=4096, minimum=1):
    return [rational(x, name) for x in array(value, name, maximum, minimum)]


def matrix(value, name, maximum=128):
    rows = [vector(row, name, maximum) for row in array(value, name, maximum)]
    if any(len(row) != len(rows[0]) for row in rows):
        raise ValueError(f"{name} must be rectangular")
    return rows


def nonnegative(value, name):
    value = rational(value, name)
    if value < 0:
        raise ValueError(f"{name} must be nonnegative")
    return value


def json_numbers(value):
    if isinstance(value, Fraction):
        return str(value)
    if isinstance(value, (tuple, list)):
        return [json_numbers(v) for v in value]
    if isinstance(value, dict):
        return {k: json_numbers(v) for k, v in value.items()}
    return value
