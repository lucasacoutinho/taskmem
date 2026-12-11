#!/usr/bin/env python3
"""Replay the pair-band state counts at horizons two and four.

Run from the repository root, outside normal builds:
    uv run --no-project --with 'python-sat==1.9.dev27' \
        python manuscript/scripts/check_pair_minimum.py

For each state s, C[s,b] means that a history ending in b may reach s,
and R[s,j,b] means that s must answer b at age j. These variables may
overapproximate the actual histories, but R[s,j,0] and R[s,j,1] cannot
both hold. An edge s --b--> q puts b in C[q], carries R[s,j,c] into
R[q,j+1,c], and, if C[s,b], puts b in R[q,0]. These are exactly the
finite constraints for answering one of the two adjacent input bits.

Reroot any candidate after D+2 leading zeros: C[0,0] and all R[0,j,0]
then hold, and every continuation is still admissible. Number its
reachable states in breadth-first discovery order, examining the zero
edge before the one edge. In that numbering active states form a prefix;
each non-root state has an incoming edge from a lower state; an edge from
s reaches at most 2*s+2; the first zero edge reaches at most state 1; and
an edge to q >= 2 has an earlier edge to q-1. The CNF enforces these
necessary symmetry conditions, not a restriction on possible machines.

Glucose supplies an UNSAT trace, but its verdict is not the certificate:
the independent checker below validates each proof addition by reverse
unit propagation, ignores deletions (retaining clauses can only make RUP
easier), and requires a final verified empty clause. The folded witnesses
are independently checked by exhaustively exploring state/suffix pairs.
The connection from this finite task to the real-valued error band is the
separate TagBand.feasible_iff result in FoldedSampler.lean.
"""

from collections import defaultdict, deque
from importlib.metadata import version
from itertools import combinations
import re
import sys


PYTHON_SAT_VERSION = "1.9.dev27"


class CNF:
    def __init__(self):
        self.variables = {}
        self.clauses = []

    def var(self, *key):
        if key not in self.variables:
            self.variables[key] = len(self.variables) + 1
        return self.variables[key]

    def add(self, *literals):
        self.clauses.append(list(literals))


def finite_task_cnf(horizon, count):
    """Necessary transition/obligation constraints for at most count states."""
    f = CNF()
    v = f.var
    active = [v("active", s) for s in range(count)]
    edges = {}
    for s in range(count):
        for b in (0, 1):
            last = min(count - 1, 2 * s + 2 - (s == 0 and b == 0))
            for q in range(last + 1):
                edges[s, b, q] = v("edge", s, b, q)

    for s in range(count):
        if s:
            f.add(-active[s], active[s - 1])
        f.add(-active[s], v("C", s, 0), v("C", s, 1))
        for b in (0, 1):
            f.add(-v("C", s, b), active[s])
            for j in range(horizon + 1):
                f.add(-v("R", s, j, b), active[s])
        for j in range(horizon + 1):
            f.add(-v("R", s, j, 0), -v("R", s, j, 1))

    f.add(active[0])
    f.add(v("C", 0, 0))
    for j in range(horizon + 1):
        f.add(v("R", 0, j, 0))

    incoming = [[] for _ in range(count)]
    for s in range(count):
        for b in (0, 1):
            targets = [(q, e) for (source, bit, q), e in edges.items()
                       if source == s and bit == b]
            choices = [e for _, e in targets]
            f.add(-active[s], *choices)
            for left, right in combinations(choices, 2):
                f.add(-left, -right)
            for q, e in targets:
                if q > s:
                    incoming[q].append(e)
                f.add(-e, active[s])
                f.add(-e, active[q])
                f.add(-e, v("C", q, b))
                f.add(-e, -v("C", s, b), v("R", q, 0, b))
                for j in range(horizon):
                    for c in (0, 1):
                        f.add(-e, -v("R", s, j, c), v("R", q, j + 1, c))
                if q >= 2:
                    earlier = [prev for (r, c, dest), prev in edges.items()
                               if (r, c) < (s, b) and dest == q - 1]
                    f.add(-e, *earlier)
    for s in range(1, count):
        f.add(-active[s], *incoming[s])
    return f


class ProofError(ValueError):
    pass


class RUPChecker:
    """Small independent DRUP checker; watched clauses survive backtracking."""

    def __init__(self, clauses, nvars):
        self.nvars = nvars
        self.values = [0] * (nvars + 1)
        self.trail = []
        self.clauses = []
        self.watches = defaultdict(list)
        self.conflict = False
        for clause in clauses:
            self._add(clause)

    def _value(self, lit):
        value = self.values[abs(lit)]
        return value if lit > 0 else -value

    def _assign(self, lit):
        value = self._value(lit)
        if value:
            return value == 1
        self.values[abs(lit)] = 1 if lit > 0 else -1
        self.trail.append(lit)
        return True

    def _propagate(self, head):
        while head < len(self.trail):
            false_lit = -self.trail[head]
            head += 1
            watched = self.watches[false_lit]
            i = 0
            while i < len(watched):
                index = watched[i]
                clause = self.clauses[index]
                if clause[1] == false_lit:
                    clause[0], clause[1] = clause[1], clause[0]
                if clause[0] != false_lit:
                    raise ProofError("invalid watch invariant")
                other = clause[1]
                if self._value(other) == 1:
                    i += 1
                    continue
                replacement = next((k for k in range(2, len(clause))
                                    if self._value(clause[k]) != -1), None)
                if replacement is not None:
                    clause[0], clause[replacement] = clause[replacement], clause[0]
                    watched[i] = watched[-1]
                    watched.pop()
                    self.watches[clause[0]].append(index)
                else:
                    if not self._assign(other):
                        return False
                    i += 1
        return True

    def _add(self, literals):
        if self.conflict:
            return
        # Tautologies impose no constraint; remove duplicate literals as well.
        clause = list(dict.fromkeys(literals))
        if any(-lit in clause for lit in clause):
            return
        possible = [lit for lit in clause if self._value(lit) != -1]
        if not possible:
            self.conflict = True
            return
        first = possible[:2]
        clause = first + [lit for lit in clause if lit not in first]
        if len(clause) >= 2:
            index = len(self.clauses)
            self.clauses.append(clause)
            self.watches[clause[0]].append(index)
            self.watches[clause[1]].append(index)
        if len(possible) == 1 and self._value(possible[0]) == 0:
            head = len(self.trail)
            if not self._assign(possible[0]) or not self._propagate(head):
                self.conflict = True

    def add_rup(self, clause):
        if not self.conflict:
            start = len(self.trail)
            consistent = True
            for lit in clause:
                if not self._assign(-lit):
                    consistent = False
                    break
            if consistent:
                consistent = self._propagate(start)
            for lit in self.trail[start:]:
                self.values[abs(lit)] = 0
            del self.trail[start:]
            if consistent:
                raise ProofError("addition is not reverse-unit-propagating")
        self._add(clause)

    def check(self, trace):
        additions = deletions = 0
        finished = False
        for number, line in enumerate(trace, 1):
            if finished:
                raise ProofError(f"line {number}: content after empty clause")
            tokens = line.split()
            deleted = bool(tokens and tokens[0] == "d")
            if deleted:
                tokens = tokens[1:]
            if not tokens or tokens[-1] != "0":
                raise ProofError(f"line {number}: missing terminator")
            literals = []
            for token in tokens[:-1]:
                if not re.fullmatch(r"-?[1-9][0-9]*", token):
                    raise ProofError(f"line {number}: invalid literal")
                lit = int(token)
                if abs(lit) > self.nvars:
                    raise ProofError(f"line {number}: variable out of range")
                literals.append(lit)
            if deleted:
                deletions += 1
                continue
            try:
                self.add_rup(literals)
            except ProofError as exc:
                raise ProofError(f"line {number}: {exc}") from exc
            additions += 1
            finished = not literals
        if not finished:
            raise ProofError("proof has no final empty clause")
        return additions, deletions


def check_checker():
    """Reject truncation, malformed lines, and a syntactic but false proof."""
    unsat = [[1, 2], [1, -2], [-1, 2], [-1, -2]]
    RUPChecker(unsat, 2).check(["1 0", "d 1 2 0", "0"])
    bad = [([], []), ([], ["0"]), ([], ["1 0", "0"]),
           (unsat, ["1"]), (unsat, ["0 0"]), (unsat, ["d x 0"]),
           (unsat, ["3 0"]), (unsat, ["1 0", "0", "0"]),
           (unsat, ["d 1 0"])]
    for clauses, trace in bad:
        try:
            RUPChecker(clauses, 2).check(trace)
        except ProofError:
            continue
        raise ProofError(f"checker accepted invalid trace {trace!r}")


def check_folded(horizon):
    """Check the explicit folded sampler against every reachable suffix."""
    bits = horizon // 2 + 1
    base = 1 << bits
    count = 2 * base - 2
    mask = (1 << (horizon + 2)) - 1

    def label(state, age):
        waiting = state >= base
        word = state - (base - 1) if waiting else state
        return (word >> ((age + waiting) // 2)) & 1

    def step(state, bit):
        if state >= base:
            return state - (base - 1)
        word = (2 * state + bit) % base
        return word if word in (0, base - 1) else word + base - 1

    seen = {(0, 0)}
    queue = deque(seen)
    while queue:
        state, suffix = queue.popleft()
        for age in range(horizon + 1):
            pair = (suffix >> age) & 3
            if pair not in (1, 2) and pair != 3 * label(state, age):
                raise ValueError(f"invalid witness at {(state, suffix, age)}")
        for bit in (0, 1):
            nxt = (step(state, bit), (2 * suffix + bit) & mask)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    states = len({state for state, _ in seen})
    suffixes = len({suffix for _, suffix in seen})
    if states != count or suffixes != 1 << (horizon + 2):
        raise ValueError("folded witness did not reach every expected state/suffix")
    return states, len(seen), suffixes


def main():
    if version("python-sat") != PYTHON_SAT_VERSION:
        raise RuntimeError(f"requires python-sat=={PYTHON_SAT_VERSION}")
    from pysat.solvers import Glucose4

    check_checker()
    print("DRUP checker: malformed and false proof self-tests passed", flush=True)
    for horizon, limit in ((2, 5), (4, 13)):
        f = finite_task_cnf(horizon, limit)
        with Glucose4(bootstrap_with=f.clauses, with_proof=True) as solver:
            if solver.solve() is not False:
                raise RuntimeError(f"D={horizon}, K={limit}: solver did not return UNSAT")
            proof = solver.get_proof()
        additions, deletions = RUPChecker(f.clauses, len(f.variables)).check(proof)
        states, pairs, suffixes = check_folded(horizon)
        if states != limit + 1:
            raise RuntimeError("witness does not meet the checked lower bound")
        print(f"D={horizon} K={limit}: {len(f.variables)} variables, "
              f"{len(f.clauses)} clauses, DRUP verified "
              f"({additions} additions, {deletions} deletions); "
              f"witness {states} states, {pairs} reachable pairs, "
              f"{suffixes} suffixes", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ProofError, RuntimeError, ValueError) as exc:
        print(f"check failed: {exc}", file=sys.stderr)
        sys.exit(1)
