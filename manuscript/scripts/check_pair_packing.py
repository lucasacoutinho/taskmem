#!/usr/bin/env python3
"""Replay the packing proof of the pair-band theorem on small even horizons.

A pattern is newest first. '?' leaves the coordinate unrestricted. '-' requires
an actually unforced coordinate. Check the generated demands for conflicts,
then traverse the folded upper bound separately. The general proof is in TeX.
"""

from functools import lru_cache
from itertools import product

from check_pair_minimum import check_folded


def bits(length):
    return map("".join, product("01", repeat=length))


def extend(n, seed, triple=None):
    """Prepend independent input pairs. An odd spare input repeats the seed
    bit, or lengthens a specified pair to three equal inputs.
    """
    length = n - len(seed)
    for word in bits(length // 2):
        fresh = "".join(x * (3 if 2 * i == triple else 2) for i, x in enumerate(word))
        if len(fresh) < length:
            fresh += seed[0]
        history = fresh + seed[0]
        yield "".join(x if x == y else "?" for x, y in zip(history, history[1:])) + seed


def replacements(n, b, r):
    """Replace disjoint sets of even-index digits by longer forced runs."""
    a = str(1 - int(b))
    s = r | 1
    if n % 2 == 1:
        if n >= s + 2:
            yield [b * s + a + "?", b * (s + 1) + a, b * (s + 2)]
    elif n == s + 1:
        yield [b * s + a, b * (s + 1)]
    elif n >= s + 3:
        yield [b * (s + j) + a + "?" * (2 - j) for j in range(3)] + [b * (s + 3)]
        yield [a + "?" + b * s + a, a + "?" + b * (s + 1)]


@lru_cache(None)
def projected(n, c, runs=()):
    """P_c(n). First construct the full packing and then restrict its first bit."""
    digits = set(bits((n + 1) // 2))
    result = []
    for b, r in runs:
        for block in replacements(n, b, r):
            for suffix in block:
                result.extend(p for p in extend(n, suffix) if p[0] == c)
            # The block covers all choices of the last digit when it is free.
            for tail in {tail for p in block for tail in expand(p[::2])}:
                for head in bits((n + 1) // 2 - len(tail)):
                    digits.remove(head + tail)
    result.extend("?".join(w).ljust(n, "?") for w in digits if w[0] == c)
    return result


def expand(partial):
    return map("".join, product(*("01" if x == "?" else x for x in partial)))


def gaps(d, b, r, runs):
    """The r-2 internal gaps, the initial gap, and the long forced prefix."""
    a = str(1 - int(b))
    for length in range(r - 1):
        for tail in projected(d - length, a, runs):
            yield b * length + "-" + tail
    for tail in projected(d - r + 3, b, runs):
        yield b * (r - 2) + tail


def switches(d, b, k, both=False):
    if k == d:
        return
    a = str(1 - int(b))
    if both and k % 2 == 0:
        # Either bit can follow the last forced bit in a two-letter seed.
        words = (p for x in "01" for y in "01" for p in extend(d - k, x + y) if p[0] == a)
    else:
        words = projected(d - k, a)
    for tail in words:
        yield "-" + a * k + tail


def positive(d, b, k, other):
    a = str(1 - int(b))
    for t in range(1, k + 1):
        triple = d - other - 1 if t == 1 and other % 2 and other > 1 else None
        yield from extend(d + 1, b + a * t, triple)
    yield from extend(d + 1, a * (k + 1 + k % 2))
    if k % 2:
        yield from extend(d + 1, b + a * k + "?")
    yield from switches(d, b, k, both=True)


def mixed(d, k, r):
    # By complementation take b=0 with k>0 and a=1 with k_a=0.
    n = d + 1
    yield from switches(d, "0", k)
    if r <= 3:
        tails = ["0000", "0001", "001?", "01??", "1?00", "1?01", "1110", "1111"]
        block = [p for suffix in tails for p in extend(d, suffix)]
        for p in block:
            if p[0] == "0":
                yield "-" + p
        if r == 3:
            for p in block:
                if p[0] == "1":
                    yield "1" + p
            for p in projected(d - 1, "0"):
                yield "1-" + p
    else:
        yield from gaps(d, "1", r, (("0", 1),))

    if k == 1:
        yield from projected(n, "0", (("0", 1),))
        if r == 2:
            yield from projected(n, "1", (("0", 1),))
        return
    even = k - k % 2
    forced = [p for t in range(1, even + 1) for p in extend(n, "0" + "1" * t)]
    forced.extend(extend(n, "1" * (even + 1)))
    if r == 2:
        for suffix in ("000", "110", "1110?"):
            forced.extend(extend(n, suffix))
        yield from forced
    else:
        forced.extend(extend(n, "0"))
        yield from (p for p in forced if p[0] == "0")


def supported(pattern, maxima, runs):
    """Independently check each demand from the assumed extrema. First
    undo any switch which requires a gap. Without adjacent opposite bits,
    ordinary equal input pairs can realize all remaining requirements.
    Otherwise a single seed must supply the change and the older tail.
    """
    if "-" in pattern:
        head, pattern = pattern.split("-")
        b = 1 - int(pattern[0])
        if head:
            if head != str(b) * len(head) or len(head) + 2 > runs[b]:
                return False
        elif not pattern.startswith(pattern[0] * (maxima[b] + 1)):
            return False
    p = pattern.rstrip("?")
    for i, (x, y) in enumerate(zip(p, p[1:])):
        if x + y in ("01", "10"):
            b = int(x)
            start = i + 1 - runs[b]
            return (start >= 0 and p[start:i + 1] == x * runs[b]
                    and len(p) - i - 1 <= max(1, maxima[b])
                    and all(bit in (y, "?") for bit in p[i + 1:]))
    return True


def count(n, patterns, maxima, runs):
    """Bit i records a previous pattern. Every prior pattern must disagree
    somewhere with the new one, including forced vs actually unforced.
    """
    different = [{x: 0 for x in "01-"} for _ in range(n)]
    seen = 0
    for p in patterns:
        if len(p) != n or not supported(p, maxima, runs):
            raise ValueError(f"unsupported demand {p}")
        conflicts = 0
        bit = seen + 1
        for x, column in zip(p, different):
            if x != "?":
                conflicts |= column[x]
                for y in column:
                    if x != y:
                        column[y] |= bit
        if conflicts != seen:
            raise ValueError(f"compatible demands at {p}, previous index {(seen ^ conflicts).bit_length()-1}")
        seen |= bit
    return seen.bit_length()


def check(d):
    states, reachable, suffixes = check_folded(d)
    minima = [None] * 3
    for i, j in product(range(1, d + 1), repeat=2):
        runs = (("0", i + 1), ("1", j + 1))
        cases = [
            ([*positive(d, "0", i, j), *positive(d, "1", j, i)], (i, j), (1, 1)),
            ([*gaps(d, "0", i + 1, runs), *gaps(d, "1", j + 1, runs)], (0, 0), (i + 1, j + 1)),
            (mixed(d, i, j + 1), (i, 0), (1, j + 1)),
        ]
        for index, (patterns, maxima, depths) in enumerate(cases):
            try:
                bound = count(d + 1, patterns, maxima, depths)
                if bound < states:
                    raise ValueError(f"{bound} demands for {states} states")
            except ValueError as error:
                raise ValueError(f"D={d}, case={index+1}, i={i}, j={j}") from error
            if minima[index] is None or bound < minima[index]:
                minima[index] = bound
    if min(minima) != states:
        raise ValueError("packing exceeds folded construction")
    projected.cache_clear()
    print(f"D={d}: {3*d*d} cases, minima {minima}, {states} states, "
          f"{reachable} reachable pairs, {suffixes} suffixes", flush=True)


if __name__ == "__main__":
    for horizon in range(4, 17, 2):
        check(horizon)
