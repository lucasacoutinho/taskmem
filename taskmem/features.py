"""Deterministic lexical hashing features; no learned semantic model is used.

The encoder is deliberately small and dependency free.  Nonzero outputs have
unit Euclidean norm.  Empty/tokenless text (or complete signed-hash cancellation)
has the zero vector.  The fingerprint describes the encoding contract, including
the dimension; changing this contract requires rebuilding stored vectors.
"""

from collections import Counter
import hashlib
import json
import math
import re
import unicodedata


_TOKEN = re.compile(r"\w+", re.UNICODE)
_VERSION = "taskmem-lexical-hash-v1"


def _dimension(dim):
    if isinstance(dim, bool) or not isinstance(dim, int) or dim < 1:
        raise ValueError("dimension must be a positive integer")
    return dim


def encoder_fingerprint(dim=128):
    """Return a stable fingerprint of the complete lexical encoder contract."""
    config = {
        "version": _VERSION,
        "dimension": _dimension(dim),
        "text_normalization": "Unicode NFKC then casefold",
        "unicode_version": unicodedata.unidata_version,
        "tokens": "Unicode regex \\w+",
        "features": "signed unigrams + adjacent bigrams weighted 0.5",
        "term_frequency": "1 + natural_log(count)",
        "hash": "BLAKE2b-128; first 8 bytes little-endian bucket; byte 8 sign",
        "normalization": "Euclidean unit norm; empty or cancelled is zero",
    }
    encoded = json.dumps(config, sort_keys=True, separators=(",", ":")).encode()
    return _VERSION + ":" + hashlib.sha256(encoded).hexdigest()


def embed(text, dim=128):
    """Encode text as normalized, finite lexical hashing features.

    This represents lexical overlap with hash collisions.  It does not establish
    semantic equivalence, entailment, relevance, or factual correctness.
    """
    dim = _dimension(dim)
    if not isinstance(text, str):
        raise ValueError("text must be a string")
    tokens = _TOKEN.findall(unicodedata.normalize("NFKC", text).casefold())
    terms = Counter("w:" + token for token in tokens)
    bigrams = Counter("b:" + a + "\x1f" + b for a, b in zip(tokens, tokens[1:]))
    buckets = [[] for _ in range(dim)]
    for counts, weight in ((terms, 1.0), (bigrams, 0.5)):
        for term, count in sorted(counts.items()):
            digest = hashlib.blake2b(term.encode("utf-8"), digest_size=16).digest()
            bucket = int.from_bytes(digest[:8], "little") % dim
            sign = 1.0 if digest[8] & 1 else -1.0
            buckets[bucket].append(sign * weight * (1.0 + math.log(count)))
    vector = [math.fsum(bucket) for bucket in buckets]
    norm = math.hypot(*vector)
    return [value / norm for value in vector] if norm else vector


def validate_vector(vector, dim=None):
    """Copy a nonempty finite numeric vector, optionally checking its dimension.

    Supplied vectors are not silently normalized: Euclidean indexing also works
    for ordinary finite vectors.  Only ``embed`` promises unit normalization.
    """
    if isinstance(vector, (str, bytes)):
        raise ValueError("vector must be a sequence of finite numbers")
    try:
        values = list(vector)
    except (TypeError, ValueError) as exc:
        raise ValueError("vector must be a sequence of finite numbers") from exc
    if not values:
        raise ValueError("vector must be nonempty")
    if dim is not None and len(values) != dim:
        raise ValueError("vector dimension does not match")
    result = []
    for value in values:
        if isinstance(value, (bool, str, bytes)):
            raise ValueError("vector coordinates must be finite numbers")
        try:
            number = float(value)
        except (TypeError, ValueError, OverflowError) as exc:
            raise ValueError("vector coordinates must be finite numbers") from exc
        if not math.isfinite(number):
            raise ValueError("vector coordinates must be finite numbers")
        result.append(number)
    return result


def distance(a, b):
    """Euclidean distance between same-dimension finite vectors."""
    a = validate_vector(a)
    b = validate_vector(b, len(a))
    result = math.dist(a, b)
    if not math.isfinite(result):
        raise ValueError("distance exceeds the supported floating-point range")
    return result


def squared_distance(a, b):
    """Squared Euclidean distance, rejecting overflow instead of emitting NaN."""
    a = validate_vector(a)
    b = validate_vector(b, len(a))
    try:
        result = math.fsum((x - y) * (x - y) for x, y in zip(a, b))
    except (OverflowError, ValueError) as exc:
        raise ValueError("squared distance exceeds the floating-point range") from exc
    if not math.isfinite(result):
        raise ValueError("squared distance exceeds the floating-point range")
    return result
