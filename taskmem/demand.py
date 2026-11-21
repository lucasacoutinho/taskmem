"""Whole-source allocation for a bounded window of labelled recall demands."""
from fractions import Fraction

from .theory_numbers import rational


def observation_weights(decay, count):
    """Integer masses proportional to decay**age, ordered from newest to oldest."""
    rate = rational(decay, "demand_decay")
    if not 0 < rate <= 1 or rate.denominator.bit_length() > 16:
        raise ValueError("demand_decay must be in (0, 1] with a denominator of at most 16 bits")
    return rate, [rate.numerator**age * rate.denominator**(count - 1 - age) for age in range(count)]


def demand_statistics(weights):
    total = sum(weights)
    if not weights:
        return {"effective_observations": "0", "mean_next_age": None}
    return {"effective_observations": str(Fraction(total**2, sum(w*w for w in weights))),
            "mean_next_age": str(Fraction(sum((age+1)*w for age, w in enumerate(weights)), total))}

def allocate_sources(candidates: list[tuple[int, int, int]], budget: int) -> tuple[list[int], int, int]:
    """Maximize covered mass, minimizing rendered characters and then source sequence on ties."""
    # Each retained cost improves strictly on every cheaper plan. This bounds
    # the frontier by both the character budget and the attainable benefits.
    plans = {0: (0, ())}
    for seq, cost, weight in sorted(candidates):
        updated = plans.copy()
        for spent, (benefit, sources) in plans.items():
            new_cost = spent + cost
            if new_cost > budget:
                continue
            candidate = (benefit + weight, (*sources, seq))
            previous = updated.get(new_cost)
            if previous is None or candidate[0] > previous[0] or (candidate[0] == previous[0] and candidate[1] < previous[1]):
                updated[new_cost] = candidate
        plans = {}
        best = -1
        for spent, plan in sorted(updated.items()):
            if plan[0] > best:
                plans[spent] = plan
                best = plan[0]
    spent = max(plans)
    benefit, sources = plans[spent]
    return list(sources), spent, benefit
