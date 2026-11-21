"""Finite demand-risk and prototype calculations for the v0.8 paper.

``run`` accepts JSON-compatible dictionaries. Rational inputs are integers or
fraction/decimal strings; rational outputs are strings. Roots and logarithms
are binary64 approximations, not outward-rounded numerical certificates.
"""
from fractions import Fraction
from itertools import combinations, product
import math

from .theory_numbers import array, integer, json_numbers, rational as _rational


def rational(value, name):
    result = _rational(value, name)
    if abs(result.numerator) > 10**9 or result.denominator > 10**9:
        raise ValueError(f"{name} exceeds the supported rational size")
    return result


def nonnegative(value, name):
    result = rational(value, name)
    if result < 0:
        raise ValueError(f"{name} must be nonnegative")
    return result


def vector(value, name, maximum=128):
    return [rational(x, name) for x in array(value, name, maximum)]


def matrix(value, name, maximum=128):
    rows = [vector(row, name, maximum) for row in array(value, name, maximum)]
    if any(len(row) != len(rows[0]) for row in rows):
        raise ValueError(f"{name} must be rectangular")
    return rows


def _weights(value, count, name="weights"):
    w = vector(value, name, maximum=256)
    if len(w) != count or any(x < 0 for x in w) or sum(w) != 1:
        raise ValueError(f"{name} must be nonnegative, normalized, and match the population")
    return w


def _losses(value, name):
    rows = matrix(value, name, maximum=128)
    if any(x < 0 or x > 1 for row in rows for x in row):
        raise ValueError(f"{name} must be in [0, 1]")
    return rows


def _risks(losses, weights):
    return [sum((w * x for w, x in zip(weights, row)), Fraction()) for row in losses]


def _root(value):
    try:
        result = math.sqrt(float(value))
    except (OverflowError, ValueError) as exc:
        raise ValueError("value exceeds the supported approximation range") from exc
    if not math.isfinite(result):
        raise ValueError("value exceeds the supported approximation range")
    return result


def _root_upper(value):
    """Least multiple of 2^-40 whose square is at least this nonnegative rational."""
    scale = 1 << 40
    numerator = value.numerator * scale**2
    floor = math.isqrt(numerator // value.denominator)
    return Fraction(floor + (floor**2 * value.denominator < numerator), scale)


def _log_upper(value):
    """Rational upper bound for ln(x) on x >= 1 by range reduction."""
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    if (1 << exponent) > value:
        exponent -= 1
    remainder = value / (1 << exponent)
    # ln(2) < 7/10 by the first four terms of exp(7/10).
    # ln(r) <= r-1 for r >= 1.
    return exponent * Fraction(7, 10) + remainder - 1


def _task_distances(obs, reps):
    if len(obs) != len(reps):
        raise ValueError("observation and representative losses must have the same candidates")
    return [[max(abs(obs[c][i] - reps[c][j]) for c in range(len(obs)))
             for j in range(len(reps[0]))] for i in range(len(obs[0]))]


def _quantize(args):
    obs = _losses(args["losses"], "losses")
    reps = _losses(args["representative_losses"], "representative_losses")
    w = _weights(args["weights"], len(obs[0]))
    d = _task_distances(obs, reps)
    k = integer(args["k"], "k", 1, len(reps[0]))
    if math.comb(len(reps[0]), k) * len(w) * k * len(obs) > 2_000_000:
        raise ValueError("quantization search exceeds the work limit")
    best = None
    for choices in combinations(range(len(reps[0])), k):
        assignment = [min(choices, key=lambda j: (row[j], j)) for row in d]
        distortion = sum((w[i] * d[i][j] ** 2 for i, j in enumerate(assignment)), Fraction())
        candidate = (distortion, choices, tuple(assignment))
        if best is None or candidate < best:
            best = candidate
    distortion, choices, assignment = best
    masses = [sum((w[i] for i, j in enumerate(assignment) if j == choice), Fraction())
              for choice in choices]
    return {"representatives": choices, "assignments": assignment, "masses": masses,
            "distortion": distortion, "task_distances": d,
            "risk_error_bound_upper": _root_upper(distortion), "risk_error_bound_approx": _root(distortion),
            "scope": "finite supplied representative pool; task-loss pseudometric; binary64 root"}


def _select(args):
    obs = _losses(args["losses"], "losses")
    w = _weights(args["weights"], len(obs[0]))
    raw = _risks(obs, w)
    reps = _losses(args.get("representative_losses", args["losses"]), "representative_losses")
    distances = _task_distances(obs, reps)
    assignment = args.get("assignments", list(range(len(w))))
    if not isinstance(assignment, list) or len(assignment) != len(w):
        raise ValueError("assignments must match observations")
    a = [integer(x, "assignment", 0, len(reps[0]) - 1) for x in assignment]
    masses = [sum((w[i] for i in range(len(w)) if a[i] == j), Fraction()) for j in range(len(reps[0]))]
    scores = _risks(reps, masses)
    distortion = sum((w[i] * distances[i][a[i]] ** 2 for i in range(len(w))), Fraction())
    encoded = _weights(args["encoded_masses"], len(masses), "encoded_masses") if "encoded_masses" in args else masses
    encoded_rows = _losses(args["encoded_losses"], "encoded_losses") if "encoded_losses" in args else reps
    if len(encoded_rows) != len(reps) or len(encoded_rows[0]) != len(masses):
        raise ValueError("encoded losses must match the candidate and representative dimensions")
    displacement = max(abs(a-b) for row, encoded_row in zip(reps, encoded_rows) for a,b in zip(row, encoded_row))
    location_error = nonnegative(args["location_error"], "location_error") if "location_error" in args else displacement
    if location_error < displacement:
        raise ValueError("location_error understates the supplied representative loss changes")
    precision = location_error + sum((abs(x-y) for x, y in zip(masses, encoded)), Fraction()) / 2
    encoded_scores = _risks(encoded_rows, encoded)
    choice = min(range(len(encoded_scores)), key=encoded_scores.__getitem__)
    result = {"choice": choice, "empirical_risks": raw, "representative_risks": scores,
              "encoded_risks": encoded_scores, "masses": masses, "distortion": distortion,
              "risk_error_bound_upper": _root_upper(distortion), "risk_error_bound_approx": _root(distortion),
              "precision_error_bound": precision}
    if "distribution_set" in args:
        distributions = array(args["distribution_set"], "distribution_set", maximum=128)
        risks_by_distribution = [_risks(obs, _weights(p, len(w), "distribution"))
                                 for p in distributions]
        robust = [max(row[i] for row in risks_by_distribution) for i in range(len(obs))]
        result.update(robust_risks=robust, robust_choice=min(range(len(robust)), key=lambda i: (robust[i], i)))
    if "delta" in args:
        delta = rational(args["delta"], "delta")
        if not 0 < delta < 1:
            raise ValueError("delta must lie in (0, 1)")
        ages = vector(args["observation_ages"], "observation_ages", maximum=256)
        if len(ages) != len(w) or any(x < 0 or x.denominator != 1 for x in ages):
            raise ValueError("observation_ages must be nonnegative integer current-time ages")
        v = nonnegative(args["drift"], "drift")
        xi = nonnegative(args.get("optimization_error", 0), "optimization_error")
        squares = sum((x*x for x in w), Fraction())
        current_age = sum((x*y for x, y in zip(w, ages)), Fraction())
        next_age = current_age + 1
        try:
            confidence = math.sqrt(math.log(2 * len(obs) / float(delta)) * float(squares) / 2)
            bound = 2 * (float(v * next_age + precision) + confidence + _root(distortion)) + float(xi)
        except (OverflowError, ValueError, ZeroDivisionError) as exc:
            raise ValueError("bound exceeds the supported approximation range") from exc
        if not math.isfinite(bound):
            raise ValueError("bound exceeds the supported approximation range")
        radius = _root_upper(_log_upper(2 * len(obs) / delta) * squares / 2)
        upper = 2 * (v * next_age + precision + radius + _root_upper(distortion)) + xi
        result.update(confidence_radius_upper=radius, excess_risk_bound_upper=upper, n_eff=1/squares, current_mean_age=current_age, next_mean_age=next_age,
                      confidence_radius_approx=confidence, precision_error_bound=precision,
                      excess_risk_bound_approx=bound,
                      assumptions="fixed finite candidates and losses in [0,1], independent demands, deterministic weights, declared drift; one decision time; binary64 approximation")
    return result


def _allocation(args):
    streams = array(args["streams"], "streams", maximum=12)
    data = integer(args["total_bits"], "total_bits", 0, 128)
    controller = integer(args.get("controller_bits", 0), "controller_bits", 0, 128)
    demand = integer(args.get("demand_bits", 0), "demand_bits", 0, 128)
    budget = data - controller - demand
    if budget < 0:
        raise ValueError("controller and demand bits exceed total_bits")
    if budget > 32:
        raise ValueError("history-bit search exceeds the work limit")
    rows = []
    for stream in streams:
        if not isinstance(stream, dict):
            raise ValueError("each stream must be an object")
        rho = rational(stream["rho"], "rho")
        if not 0 < rho < 1:
            raise ValueError("rho must lie in (0, 1)")
        probs = vector(stream["age_weights"], "age_weights", maximum=129)
        if any(p < 0 for p in probs):
            raise ValueError("age_weights must be nonnegative")
        rows.append((rho, probs))
    if sum((sum(p) for _, p in rows), Fraction()) != 1:
        raise ValueError("age_weights across streams must sum to one")
    # Dynamic programming over exact used history bits, lexicographic tie-breaking.
    dp = {0: (Fraction(), ())}
    for rho, probs in rows:
        costs = [sum((p * rho ** (2 * max(s-j, 0)) / 4 for j, p in enumerate(probs)), Fraction())
                 for s in range(budget + 1)]
        new = {}
        for used, (value, alloc) in dp.items():
            for s in range(budget-used+1):
                cand = (value + costs[s], alloc + (s,))
                if used+s not in new or cand < new[used+s]:
                    new[used+s] = cand
        dp = new
    used, (loss, allocation) = min(dp.items(), key=lambda x: (x[1][0], x[0], x[1][1]))
    return {"allocation": allocation, "surrogate_risk": loss, "history_bits": used,
            "demand_bits": demand, "controller_bits": controller, "total_bits": data,
            "scope": "exact finite independent-stream surrogate, local event ages; controller bits supplied by caller"}


def _moments(args):
    points = matrix(args["points"], "points", maximum=128)
    weights = vector(args["weights"], "weights", maximum=128)
    labels = args["groups"]
    if len(points) != len(weights) or not isinstance(labels, list) or len(labels) != len(points):
        raise ValueError("points, weights and groups must match")
    if any(w < 0 for w in weights) or sum(weights) <= 0:
        raise ValueError("weights must be nonnegative with positive total")
    labels = [integer(x, "group", 0, 127) for x in labels]
    groups = []
    for label in sorted(set(labels)):
        indices = [i for i in range(len(labels)) if labels[i] == label]
        mass = sum((weights[i] for i in indices), Fraction())
        if mass == 0:
            raise ValueError("each group must have positive mass")
        sums = [sum((weights[i] * points[i][d] for i in indices), Fraction()) for d in range(len(points[0]))]
        q = sum((weights[i] * sum((x*x for x in points[i]), Fraction()) for i in indices), Fraction())
        center = [s/mass for s in sums]
        residual = q - sum((s*s for s in sums), Fraction()) / mass
        groups.append({"group": label, "mass": mass, "sum": sums, "square_sum": q,
                       "center": center, "unnormalized_distortion": residual})
    total = sum(weights)
    distortion = sum((g["unnormalized_distortion"] for g in groups), Fraction()) / total
    merge = []
    for a, b in combinations(groups, 2):
        cost = a["mass"] * b["mass"] / (a["mass"] + b["mass"]) * sum(
            ((x-y)**2 for x, y in zip(a["center"], b["center"])), Fraction())
        merge.append({"groups": [a["group"], b["group"]], "cost": cost})
    result = {"total_weight": total, "groups": groups, "distortion": distortion, "merge_costs": merge}
    if "lipschitz" in args:
        lip = nonnegative(args["lipschitz"], "lipschitz")
        result["lipschitz_bound_approx"] = float(lip) * _root(distortion)
        result["lipschitz_bound_upper"] = lip * _root_upper(distortion)
    if "smoothness" in args:
        result["smooth_bound"] = nonnegative(args["smoothness"], "smoothness") * distortion / 2
    return result


def _drifting_aggregate(args):
    ages = vector(args["observation_ages"], "observation_ages", maximum=256)
    if any(x < 0 or x.denominator != 1 for x in ages):
        raise ValueError("observation_ages must be nonnegative integers")
    weights = _weights(args["weights"], len(ages))
    v = nonnegative(args["drift"], "drift")
    variance = nonnegative(args["variance_bound"], "variance_bound")
    distortion = nonnegative(args.get("expected_distortion", 0), "expected_distortion")
    lip = nonnegative(args.get("lipschitz", 0), "lipschitz")
    age = sum((x*y for x, y in zip(weights, ages)), Fraction())
    squares = sum((x*x for x in weights), Fraction())
    mse = (v*age)**2 + variance*squares
    return {"current_mean_age": age, "next_mean_age": age+1, "weight_squares": squares,
            "mse_bound": mse, "prototype_rmse_bound_upper": lip*_root_upper(distortion)+_root_upper(mse),
            "prototype_rmse_bound_approx": float(lip)*_root(distortion)+_root(mse),
            "assumptions": "independent observations, deterministic normalized weights, declared mean drift and variance bounds; binary64 root"}


def run(op, args):
    """Run quantize, select, allocation, moments, or drifting_aggregate."""
    if not isinstance(args, dict):
        raise ValueError("args must be an object")
    operations = {"quantize": _quantize, "select": _select, "allocation": _allocation,
                  "moments": _moments, "drifting_aggregate": _drifting_aggregate}
    if not isinstance(op, str) or op not in operations:
        raise ValueError("unknown operation")
    try:
        return json_numbers(operations[op](args))
    except KeyError as exc:
        raise ValueError(f"missing required argument: {exc.args[0]}") from exc
