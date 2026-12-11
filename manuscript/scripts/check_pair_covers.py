#!/usr/bin/env python3
"""Integer-only finite part of the pair-band proof in causal_memory.tex.

Run with python3 -B manuscript/scripts/check_pair_covers.py [--tables].
A pattern is newest first. A star imposes no requirement. For states with
forced prefix 0^d, the word obtained by reading age D after D-j additional
zeros at coordinate j covers every forced coordinate. These words form a
set closed under prepending zero and dropping the last bit. Count distinct
words as a lower bound on states, even when several states give one word.
Complementing all bits gives the other side of each table.
"""

import argparse
from functools import lru_cache
from itertools import product

from check_pair_minimum import check_folded


def pairs(history):
    return "".join(a if a == b else "*" for a, b in zip(history, history[1:]))


def descendants(seed):
    """The seed's first forced bit occurs as a last input on some history."""
    n = len(seed)
    for length in range(n):
        for fresh in product("01", repeat=length):
            yield pairs("".join(fresh) + seed[0]) + seed[:n - length]


def options(pattern):
    """A bit set of all binary completions, with the newest bit most significant."""
    words = product(*("01" if bit == "*" else bit for bit in pattern))
    return sum(1 << int("".join(w), 2) for w in words)


def minimum_cover(requirements, chains):
    # A smaller clause implies any clause containing it.
    groups = []
    for mask in sorted(requirements, key=lambda x: (x.bit_count(), x)):
        if not any(mask & prev == prev for prev in groups):
            groups.append(mask)

    def feasible(chosen, limit):
        remaining = limit - chosen.bit_count()
        if remaining < 0:
            return False
        first = packed = 0
        for group in groups:
            if group & chosen:
                continue
            if not group & packed:
                # Pairwise disjoint unmet clauses need different new words.
                packed |= group
                remaining -= 1
                if remaining < 0:
                    return False
            if not first:
                first = group
        if not first:
            return True
        # Every solution must take at least one of these words, together
        # with all its shifts. Explore every choice until one suffices.
        while first:
            bit = first & -first
            first -= bit
            if feasible(chosen | chains[bit.bit_length() - 1], limit):
                return True
        return False

    if not groups or any(mask == 0 for mask in groups):
        raise ValueError("expected nonempty cover requirements")
    # Any nonempty closed family contains the all-zero word.
    low, high = 0, len(chains)
    while high - low > 1:
        middle = (low + high) // 2
        if feasible(1, middle):
            high = middle
        else:
            low = middle
    return high


def cover_tables(n):
    histories = {pairs(h) for h in product("01", repeat=n + 1)}
    # Prefix zero leaves at most 2^(n-1) candidate words. A zero shift
    # divides the integer index by two, so each chain is computed exactly.
    chains = [1]
    for word in range(1, 1 << (n - 1)):
        chains.append((1 << word) | chains[word // 2])

    @lru_cache(None)
    def requirements(seed, depth):
        patterns = histories if seed is None else descendants(seed.ljust(n, "*")[:n])
        return frozenset(options(p) for p in patterns if p.startswith("0" * depth))

    @lru_cache(None)
    def solve(groups):
        return minimum_cover(groups, chains)

    def entry(first, second, depth):
        return solve(requirements(None, depth) | requirements(first, depth)
                     | requirements(second, depth))

    ordinary = {(a, b): entry("0" + "1" * a, "1" + "0" * b, 1)
                for a, b in product(range(n), repeat=2)}
    runs = {(a, b): entry("0" * a + "1", "1" * b + "0", a - 1)
            for a, b in product(range(2, n + 1), repeat=2)}
    return ordinary, runs


def check(horizon, tables):
    n = horizon + 1
    ordinary, runs = cover_tables(n)
    if tables:
        for name, matrix, indices in (("k", ordinary, range(n)), ("r", runs, range(2, n + 1))):
            print(f"D={horizon} {name} rows and columns {indices.start}..{indices.stop - 1}")
            for a in indices:
                print(*(matrix[a, b] for b in indices))

    def switches(k):
        return 0 if k == horizon else 1 << ((n - k - 2) // 2)

    def extra(r):
        # Disjoint classes with forced prefix b^j, then an unforced age,
        # then the opposite bit. The last term uses the equality case of
        # the two alignments lemma proved in the paper.
        partial = sum(1 << ((n - j - 2) // 2) for j in range(1, r - 1))
        return partial + switches(0) + int(r <= horizon - 2)

    first = min(value + ordinary[b, a] + switches(a) + switches(b)
                for (a, b), value in ordinary.items() if (a, b) != (0, 0))
    second = min(value + runs[b, a] + extra(a) + extra(b)
                 for (a, b), value in runs.items())
    states, reachable, suffixes = check_folded(horizon)
    if min(first, second) != states:
        raise ValueError(f"D={horizon}: bounds {first}, {second} vs witness {states}")
    print(f"D={horizon}: lower bounds {first}, {second}; minimum {states} states; "
          f"{reachable} reachable pairs, {suffixes} suffixes", flush=True)


def self_test():
    # Compare the search against every nonempty family of constraints
    # drawn from the nine partial words 0?? of length three.
    groups = [options("0" + a + b) for a, b in product("01*", repeat=2)]
    chains = [1, 3, 7, 11]
    for subset in range(1, 1 << len(groups)):
        required = [g for i, g in enumerate(groups) if subset >> i & 1]
        expected = min(mask.bit_count() for mask in range(1, 16)
                       if all(mask & g for g in required)
                       and all(not (mask >> i & 1) or mask >> (i // 2) & 1 for i in range(4)))
        if minimum_cover(required, chains) != expected:
            raise ValueError(f"cover self-test failed for {required}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", action="store_true", help="print the two cover matrices")
    args = parser.parse_args()
    self_test()
    for d in (2, 4, 6, 8):
        check(d, args.tables)
