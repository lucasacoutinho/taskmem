"""Source-backed prototype snapshots and Euclidean radius search.

Training uses minibatch exponential moving averages of optimization statistics.
Those statistics are *not* historical event weights.  Published temporal views
are recomputed from original records after freezing a source partition.

All certificates concern the supplied Euclidean feature space, not semantics.
Arithmetic is binary64 with conservative pruning margins, not formal interval
arithmetic.  Search expects an unmodified snapshot produced by this module;
callers must bind a persisted snapshot to the source revision it indexes.
"""

import math
import random
import sys

from .features import validate_vector


SCHEMA_VERSION = 1
_MARGIN_FACTOR = 32.0


def _integer(value, name, minimum=0):
    if isinstance(value, bool) or not isinstance(value, int) or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    return value


def _finite(value, name):
    if isinstance(value, (bool, str, bytes)):
        raise ValueError(f"{name} must be a finite number")
    try:
        result = float(value)
    except (TypeError, ValueError, OverflowError) as exc:
        raise ValueError(f"{name} must be a finite number") from exc
    if not math.isfinite(result):
        raise ValueError(f"{name} must be a finite number")
    return result


def _sum(values):
    try:
        result = math.fsum(values)
    except (OverflowError, ValueError) as exc:
        raise ValueError("statistics exceed the supported floating-point range") from exc
    if not math.isfinite(result):
        raise ValueError("statistics exceed the supported floating-point range")
    return result


def _sq(a, b):
    return _sum((x - y) * (x - y) for x, y in zip(a, b))


def _norm_sq(a):
    return _sum(x * x for x in a)


def _dist(a, b):
    result = math.dist(a, b)
    if not math.isfinite(result):
        raise ValueError("distance exceeds the supported floating-point range")
    return result


def _nearest(vector, centers):
    return min(range(len(centers)), key=lambda j: (_sq(vector, centers[j]), j))


def _initial_centers(vectors, k, rng):
    """Seeded k-means++ with deterministic fallbacks for identical vectors."""
    chosen = [rng.randrange(len(vectors))]
    nearest = [_sq(vector, vectors[chosen[0]]) for vector in vectors]
    while len(chosen) < k:
        total = _sum(nearest)
        if total == 0.0:
            selected = next(i for i in range(len(vectors)) if i not in chosen)
        else:
            threshold = rng.random() * total
            cumulative = 0.0
            selected = None
            for i, weight in enumerate(nearest):
                cumulative += weight
                if weight > 0.0 and cumulative > threshold:
                    selected = i
                    break
            if selected is None:
                selected = max(i for i, weight in enumerate(nearest) if weight > 0.0)
        chosen.append(selected)
        nearest = [min(old, _sq(vector, vectors[selected]))
                   for old, vector in zip(nearest, vectors)]
    return [list(vectors[i]) for i in chosen]


def _train(vectors, k, seed, epochs, alpha, batch_size):
    rng = random.Random(seed)
    centers = _initial_centers(vectors, k, rng)
    # Pseudo-counts stabilize optimization only.  They are never source mass.
    counts = [1e-3] * k
    sums = [[1e-3 * value for value in center] for center in centers]
    dim = len(vectors[0])
    steps = 0
    for _ in range(epochs):
        order = list(range(len(vectors)))
        rng.shuffle(order)
        for start in range(0, len(order), batch_size):
            groups = [[] for _ in range(k)]
            for i in order[start:start + batch_size]:
                groups[_nearest(vectors[i], centers)].append(i)
            for j, members in enumerate(groups):
                batch_sum = [_sum(vectors[i][d] for i in members) for d in range(dim)]
                counts[j] = (1.0 - alpha) * counts[j] + alpha * len(members)
                sums[j] = [(1.0 - alpha) * old + alpha * new
                           for old, new in zip(sums[j], batch_sum)]
                if counts[j] > 0.0:
                    centers[j] = [value / counts[j] for value in sums[j]]
            steps += 1
    return centers, steps


def _moments(records, members, weights, dim, cluster_id):
    weight_sum = _sum(weights[i] for i in members)
    source_sum = [_sum(weights[i] * records[i]["vector"][d] for i in members)
                  for d in range(dim)]
    sum_sq = _sum(weights[i] * _norm_sq(records[i]["vector"]) for i in members)
    if weight_sum > 0.0:
        centroid = [value / weight_sum for value in source_sum]
        distortion_sum = _sum(weights[i] * _sq(records[i]["vector"], centroid)
                              for i in members)
        # S dot c is algebraically ||S||^2/N, but avoids overflowing ||S||^2
        # when both the centroid and the final moment expression are finite.
        moment_form = max(0.0, sum_sq - _sum(value * coord
                                           for value, coord in zip(source_sum, centroid)))
    else:
        centroid = None
        distortion_sum = moment_form = 0.0
    return {
        "id": cluster_id,
        "count": len(members),
        "weight_sum": weight_sum,
        "sum": source_sum,
        "sum_sq": sum_sq,
        "centroid": centroid,
        "distortion_sum": distortion_sum,
        "moment_distortion_sum": moment_form,
        "moment_identity_residual": distortion_sum - moment_form,
    }


def _view_name(decay):
    if decay is None:
        return "all_time"
    if decay == 86400.0:
        return "decay_1d"
    if decay == 2592000.0:
        return "decay_30d"
    return "decay_" + format(decay, ".17g") + "s"


def build_snapshot(records, k=8, seed=0, epochs=3, now=None,
                   decay_seconds=(86400.0, 2592000.0, None), alpha=0.25,
                   batch_size=64):
    """Build a deterministic source-backed prototype index and temporal views.

    Each input has ``id`` (unique integer), ``text`` (string), ``created_at``
    (finite event-time Unix seconds), and a same-dimension finite ``vector``.
    ``now=None`` uses the latest record timestamp, or zero for an empty input.
    Ages are clipped at zero for future events.  Decay times are e-fold times,
    not half-lives.  Temporal weights are rescaled by their largest value to
    avoid total underflow: original_weight = exp(weight_scale_log) * weight.
    This common scale does not alter normalized means or distortion bounds.

    Training ignores event time.  Its ``alpha`` measures optimization steps;
    each published temporal view is independently refreshed from source data.
    Empty final clusters are omitted, so effective_k can be smaller than k.
    Memberships are frozen before exact-source means and radii are refreshed;
    no global k-means optimum or nearest-final-centroid partition is promised.
    """
    _integer(k, "k", 1)
    _integer(epochs, "epochs")
    _integer(batch_size, "batch_size", 1)
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise ValueError("seed must be an integer")
    alpha = _finite(alpha, "alpha")
    if not 0.0 < alpha <= 1.0:
        raise ValueError("alpha must be in (0, 1]")
    try:
        decays = list(decay_seconds)
    except TypeError as exc:
        raise ValueError("decay_seconds must be a sequence") from exc
    for i, decay in enumerate(decays):
        if decay is not None:
            decays[i] = _finite(decay, "decay_seconds entry")
            if decays[i] <= 0.0:
                raise ValueError("decay times must be positive")
    if len(set(decays)) != len(decays):
        raise ValueError("decay views must be distinct")
    try:
        source_records = list(records)
    except TypeError as exc:
        raise ValueError("records must be an iterable of dictionaries") from exc
    clean = []
    ids = set()
    dim = None
    for record in source_records:
        if not isinstance(record, dict):
            raise ValueError("records must contain dictionaries")
        identifier = record.get("id")
        if isinstance(identifier, bool) or not isinstance(identifier, int):
            raise ValueError("record id must be an integer")
        if identifier in ids:
            raise ValueError("record ids must be unique")
        ids.add(identifier)
        if not isinstance(record.get("text"), str):
            raise ValueError("record text must be a string")
        vector = validate_vector(record.get("vector"), dim)
        dim = len(vector)
        _norm_sq(vector)  # Fail explicitly when source moments would overflow.
        clean.append({"id": identifier, "text": record["text"],
                      "created_at": _finite(record.get("created_at"), "created_at"),
                      "vector": vector})
    clean.sort(key=lambda record: record["id"])
    now = max((record["created_at"] for record in clean), default=0.0) if now is None else _finite(now, "now")
    dim = dim or 0
    ages = [max(0.0, now - record["created_at"]) for record in clean]
    if not all(math.isfinite(age) for age in ages):
        raise ValueError("event ages exceed the supported floating-point range")
    vectors = [record["vector"] for record in clean]
    if clean:
        centers, steps = _train(vectors, min(k, len(clean)), seed, epochs, alpha, batch_size)
        grouped = [[] for _ in centers]
        for i, vector in enumerate(vectors):
            grouped[_nearest(vector, centers)].append(i)
        groups = [members for members in grouped if members]
    else:
        groups, steps = [], 0
    clusters = []
    uniform = [1.0] * len(clean)
    for j, members in enumerate(groups):
        moments = _moments(clean, members, uniform, dim, j)
        center = moments["centroid"]
        radius = max(_dist(vectors[i], center) for i in members)
        # Round outward once; pruning adds a dimension-scaled safety margin.
        radius = math.nextafter(radius, math.inf) if radius > 0.0 else 0.0
        clusters.append({"id": j, "member_ids": [clean[i]["id"] for i in members],
                         "center": center, "radius": radius,
                         "distortion_sum": moments["distortion_sum"]})
    views = []
    for decay in decays:
        if decay is None or not clean:
            weights, scale = uniform, 0.0
        else:
            latest = max(min(now, record["created_at"]) for record in clean)
            scale = -(now - latest) / decay
            if not math.isfinite(scale):
                raise ValueError("decay scale exceeds the supported floating-point range")
            # Relative ages can still underflow individually, but at least one
            # source has weight one; an entire nonempty view never disappears.
            # Subtract event times directly, not two very large ages: the
            # latter would erase time differences in an extremely old snapshot.
            weights = [math.exp(-(latest - min(now, record["created_at"])) / decay)
                       for record in clean]
        view_clusters = [_moments(clean, members, weights, dim, j)
                         for j, members in enumerate(groups)]
        total_weight = _sum(weights)
        distortion = (_sum(item["distortion_sum"] for item in view_clusters) / total_weight
                      if total_weight > 0.0 else 0.0)
        views.append({"name": _view_name(decay), "decay_seconds": decay,
                      "weight_scale_log": scale, "total_weight": total_weight,
                      "distortion": distortion, "clusters": view_clusters,
                      "unit_lipschitz_error_bound": math.sqrt(distortion),
                      "unit_hessian_error_bound": distortion / 2.0})
    return {
        "schema_version": SCHEMA_VERSION,
        "created_at": now,
        "dimension": dim,
        "config": {"requested_k": k, "effective_k": len(clusters), "seed": seed,
                   "epochs": epochs, "optimizer_alpha": alpha, "batch_size": batch_size,
                   "optimizer_steps": steps, "optimizer": "minibatch EMA k-means inspired",
                   "partition": "frozen nearest optimizer centers; exact-source refresh",
                   "temporal_clock": "created_at event timestamp; future ages clipped to zero",
                   "default_now": "latest source timestamp",
                   "decay_convention": "e-fold time; common log rescaling per view"},
        "records": clean,
        "clusters": clusters,
        "views": views,
        "certificate": {
            "scope": "Euclidean supplied feature space; not semantic relevance or factual accuracy",
            "source_partition": "each source appears in exactly one nonempty geometric cluster",
            "moments": "fresh source N/S/Q; count=raw sources, weight_sum=N, sum=S, sum_sq=Q",
            "prototype_bounds": "L*sqrt(D) for Lipschitz queries; beta*D/2 for bounded-Hessian queries",
            "arithmetic": "binary64; exact-source means up to rounding; direct nonnegative distortion",
            "optimizer_statistics_are_event_moments": False,
        },
    }


def metric_search(snapshot, query_vector, k=8, max_groups=None):
    """Rank source vectors by Euclidean distance with radius-based pruning.

    A group center c and covering radius r give the lower bound
    max(0, ||query-c||-r).  Unvisited groups whose bounds exceed the current
    kth distance cannot improve the result.  Equality is searched so that source
    ID tie-breaking is deterministic.  ``max_groups`` can stop early, in which
    case ``exact`` is false unless the remaining bounds already certify ranking.

    ``exact`` means complete top-k under this binary64 metric implementation and
    its safety margin, not a formal real-arithmetic or semantic correctness proof.
    The input must be an unmodified ``build_snapshot`` result for its source set.
    """
    _integer(k, "k")
    if max_groups is not None:
        _integer(max_groups, "max_groups")
    if not isinstance(snapshot, dict) or snapshot.get("schema_version") != SCHEMA_VERSION:
        raise ValueError("unsupported prototype snapshot")
    dimension = snapshot.get("dimension")
    _integer(dimension, "snapshot dimension")
    query = validate_vector(query_vector, dimension if dimension else None)
    records = snapshot.get("records", [])
    groups = snapshot.get("clusters", [])
    by_id = {}
    for record in records:
        identifier = record["id"]
        if identifier in by_id:
            raise ValueError("snapshot contains duplicate source ids")
        by_id[identifier] = validate_vector(record["vector"], dimension)
    if bool(records) != bool(groups):
        raise ValueError("snapshot groups do not cover its records")
    target = min(k, len(records))
    ordered = []
    seen = set()
    for group in groups:
        center = validate_vector(group["center"], dimension)
        radius = _finite(group["radius"], "radius")
        if radius < 0.0 or not group["member_ids"]:
            raise ValueError("snapshot radius/group is invalid")
        for identifier in group["member_ids"]:
            if identifier not in by_id or identifier in seen:
                raise ValueError("snapshot groups must partition its source ids")
            seen.add(identifier)
        center_distance = _dist(query, center)
        margin = (_MARGIN_FACTOR * sys.float_info.epsilon * (dimension + 2)
                  * max(1.0, center_distance, radius))
        lower_bound = max(0.0, center_distance - radius - margin)
        ordered.append((lower_bound, group["id"], group))
    if seen != set(by_id):
        raise ValueError("snapshot groups do not cover its records")
    ordered.sort(key=lambda item: (item[0], item[1]))
    best = []
    examined = searched = 0
    for lower_bound, _, group in ordered:
        if target == 0:
            break
        if len(best) == target and lower_bound > best[-1][0]:
            break
        if max_groups is not None and searched >= max_groups:
            break
        for identifier in group["member_ids"]:
            value = _dist(query, by_id[identifier])
            best.append((value, identifier))
            examined += 1
        best.sort(key=lambda item: (item[0], item[1]))
        best = best[:target]
        searched += 1
    remaining = ordered[searched][0] if searched < len(ordered) else None
    exact = (target == 0 or searched == len(ordered)
             or (len(best) == target and remaining is not None and remaining > best[-1][0]))
    matches = []
    for value, identifier in best:
        square = value * value
        if not math.isfinite(square):
            raise ValueError("squared query distance exceeds the floating-point range")
        matches.append({"id": identifier, "distance": value, "squared_distance": square})
    return {"matches": matches, "exact": bool(exact), "requested_k": k,
            "effective_k": target, "searched_groups": searched,
            "total_groups": len(groups), "examined_records": examined,
            "remaining_lower_bound": remaining,
            "certificate": {
                "scope": "Euclidean feature metric only; no semantic or answer guarantee",
                "method": "covering-radius triangle inequality; strict cutoff and source-id ties",
                "arithmetic": "binary64 with outward radius and dimension-scaled safety margin",
                "margin_factor": _MARGIN_FACTOR,
                "snapshot_requirement": "unmodified build_snapshot output bound to its source revision",
            }}
