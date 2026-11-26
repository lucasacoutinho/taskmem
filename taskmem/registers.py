"""Bounded binary retrospective registers with exact rational readouts.

The caller persists the returned state. The public-clock sampler requires
elapsed time. Full and stored-phase registers can operate without it; supplying
time also checks age validity and stored-phase consistency. Readouts assume
that the requested past event exists. No source history is retained.
"""
from fractions import Fraction
from itertools import combinations
from math import log2

from .theory_numbers import rational, shorter_word_count


MAX_BITS = 4_096
MAX_NUMBER_BITS = 12_000
MAX_PARAMETER_BITS = 2_048


def _int(value, name, minimum=0):
    if type(value) is not int or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    return value


def _rational(value, name):
    result = rational(value, name, max_chars=1250)
    if max(result.numerator.bit_length(), result.denominator.bit_length()) > MAX_PARAMETER_BITS:
        raise ValueError(f"{name} exceeds rational resource limit")
    return result


def _fraction(value):
    if max(value.numerator.bit_length(), value.denominator.bit_length()) > MAX_NUMBER_BITS:
        raise ValueError("result exceeds rational resource limit")
    return {"numerator": value.numerator, "denominator": value.denominator}


def _bounded_sum(values):
    total = Fraction()
    for value in values:
        total += value
        if max(total.numerator.bit_length(), total.denominator.bit_length()) > MAX_NUMBER_BITS:
            raise ValueError("sum exceeds rational resource limit")
    return total


def _least_power(rho, target):
    """Least n with rho**n <= target, bounded by the kernel resource limit."""
    if target >= 1:
        return 0
    limit = min(MAX_BITS, MAX_NUMBER_BITS // max(rho.numerator.bit_length(), rho.denominator.bit_length()))
    lo, hi = 0, 1
    while rho ** hi > target:
        if hi == limit:
            raise ValueError("required precision exceeds register resource limit")
        lo, hi = hi, min(hi * 2, limit)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if rho ** mid <= target:
            hi = mid
        else:
            lo = mid
    return hi


def _config(args):
    family = args.get("family")
    if family not in ("full", "stride", "phase"):
        raise ValueError("family must be full, stride, or phase")
    rho = _rational(args.get("rho"), "rho")
    epsilon = _rational(args.get("epsilon"), "epsilon")
    horizon = _int(args.get("horizon"), "horizon")
    if not 0 < rho < 1:
        raise ValueError("rho must be strictly between 0 and 1")
    if epsilon < 0:
        raise ValueError("epsilon must be nonnegative")
    stride = 1 if family == "full" else _int(args.get("stride"), "stride", 1)
    if family != "full" and horizon % stride:
        raise ValueError("horizon must be divisible by stride")
    return family, rho, epsilon, horizon, stride


def _plan(args):
    family, rho, epsilon, horizon, stride = _config(args)
    if horizon > MAX_BITS:
        raise ValueError("horizon exceeds register resource limit")
    if epsilon >= Fraction(1, 2):
        return {"family": family, "constructible": True, "width_bits": 0, "tail_bits": 0,
                "sample_bits": 0, "error_bound": _fraction(Fraction(1, 2)),
                "minimum_bits": 0, "capacity_basis": "exact", "public_clock_minimum_bits": 0,
                "resources": {"payload_bits": 0, "phase_bits": 0, "public_clock_for_update_or_read": False,
                              "elapsed_time_for_query_validation": True}}
    if family == "full":
        if epsilon == 0:
            return {"family": family, "constructible": False,
                    "reason": "zero tolerance has no finite full-register truncation",
                    "minimum_bits": None,
                    "no_finite_memory_proved": rho <= Fraction(1, 2)}
        k = _least_power(rho, 2 * epsilon)
        width = 0 if k == 0 else horizon + k
        if width > MAX_BITS:
            raise ValueError("register width exceeds resource limit")
        exact = epsilon >= Fraction(1, 2) or (
            rho <= Fraction(1, 2) and (horizon == 0 or 2 * epsilon < 1 - rho))
        return {"family": family, "constructible": True, "width_bits": width,
                "tail_bits": k, "error_bound": _fraction(rho ** k / 2),
                "minimum_bits": width if exact else None,
                "capacity_basis": "exact" if exact else "upper_bound_only",
                "resources": {"payload_bits": width, "phase_bits": 0,
                              "public_clock_for_update_or_read": False,
                              "elapsed_time_for_query_validation": True}}
    m = horizon // stride
    samples = m + 1
    phase_bits = (stride - 1).bit_length() if family == "phase" else 0
    width = samples + phase_bits
    if width > MAX_BITS:
        raise ValueError("register width exceeds resource limit")
    if stride > MAX_BITS or (stride + 1) * max(rho.numerator.bit_length(), rho.denominator.bit_length()) > MAX_NUMBER_BITS:
        raise ValueError("stride exceeds rational resource limit")
    weight = (1 - rho) * rho ** (stride - 1)
    error = (1 - weight) / 2
    feasible = error <= epsilon
    coarse_exact = (rho < Fraction(1, 2) and 2 * epsilon < 1 - rho ** stride
                    and feasible)
    phase_exact = (family == "phase" and stride == 2 and m >= 1
                   and rho < Fraction(1, 3) and feasible
                   and 2 * epsilon < 1 - 2 * rho ** 2)
    minimum = (0 if epsilon >= Fraction(1, 2) else
               samples if family == "stride" and coarse_exact else
               width if phase_exact else None)
    return {"family": family, "constructible": feasible, "width_bits": width,
            "sample_bits": samples, "error_bound": _fraction(error),
            "minimum_bits": minimum,
            "capacity_basis": "exact" if minimum is not None else "upper_bound_only" if feasible else "sampler_tolerance_not_met",
            "public_clock_minimum_bits": 0 if epsilon >= Fraction(1, 2) else samples if coarse_exact else None,
            "resources": {"payload_bits": samples, "phase_bits": phase_bits,
                          "public_clock_for_update_or_read": family == "stride",
                          "elapsed_time_for_query_validation": True}}


def _similarities(args):
    symbols = _int(args.get("symbols"), "symbols", 2)
    horizon = _int(args.get("horizon"), "horizon")
    rho = _rational(args.get("rho"), "rho")
    diameter = _rational(args.get("diameter"), "diameter")
    separation = _rational(args.get("separation"), "separation")
    epsilon = _rational(args.get("epsilon"), "epsilon")
    if not 0 < rho < 1 or diameter <= 0 or separation <= 0 or epsilon < 0:
        raise ValueError("require 0 < rho < 1, positive diameter and separation, and nonnegative epsilon")
    if separation > diameter:
        raise ValueError("separation cannot exceed diameter")
    if horizon > MAX_BITS:
        raise ValueError("horizon exceeds register resource limit")
    assumptions = ["all symbol sequences admissible", "common similarity ratio",
                   "distinct images separated by at least separation", "diameter at most diameter"]
    if epsilon == 0:
        return {"family": "similarities", "conditional_on": assumptions,
                "no_finite_memory": True, "upper_bits": None, "lower_bits": None}
    ku = _least_power(rho, epsilon / diameter)
    if horizon + ku > MAX_BITS:
        raise ValueError("register width exceeds resource limit")
    # Largest k >= 1 for which 2 epsilon < separation * rho**(k-1).
    kl = 0
    if 2 * epsilon < separation:
        # First n such that rho**n <= 2 epsilon / separation equals largest k.
        kl = _least_power(rho, 2 * epsilon / separation)
    if (horizon + max(ku, kl) + 1) * symbols.bit_length() > MAX_NUMBER_BITS:
        raise ValueError("similarities state count exceeds resource limit")
    lower_states = symbols ** (horizon + kl) if kl else 1
    upper_states = shorter_word_count(symbols, horizon + ku + 1)
    return {"family": "similarities", "conditional_on": assumptions,
            "lower_k": kl, "upper_k": ku,
            "lower_states": lower_states, "upper_states": upper_states,
            "lower_bits": (lower_states - 1).bit_length(),
            "upper_bits": (upper_states - 1).bit_length()}



def _interval_maps(args, rho, diameter, separation):
    """Validate affine images of [0, diameter] and the public initial point."""
    if "maps" not in args and "initial" not in args:
        return {}
    initial = _rational(args.get("initial"), "initial")
    maps = args.get("maps")
    if not 0 <= initial <= diameter or not isinstance(maps, list) or len(maps) != args["symbols"] or len(maps) > 128:
        raise ValueError("supply an initial point in [0, diameter] and one map per symbol (up to 128)")
    intervals, normalized = [], []
    for m in maps:
        if not isinstance(m, dict) or set(m) != {"sign", "offset"} or type(m["sign"]) is not int or abs(m["sign"]) != 1:
            raise ValueError("each map requires an offset and integer sign +1 or -1")
        offset = _rational(m["offset"], "offset")
        lo, hi = sorted((offset, offset + m["sign"] * rho * diameter))
        if lo < 0 or hi > diameter:
            raise ValueError("map image leaves the declared interval")
        intervals.append((lo, hi))
        normalized.append({"sign": m["sign"], "offset": str(offset)})
    intervals.sort()
    if any(right[0] - left[1] < separation for left, right in zip(intervals, intervals[1:])):
        raise ValueError("map images violate the declared separation")
    return {"maps": normalized, "initial": str(initial)}


def _similarity_register(op, args, spec, native):
    plan = _similarities(spec)
    rho, diameter, separation = (_rational(spec[k], k) for k in ("rho", "diameter", "separation"))
    geometry = _interval_maps(spec, rho, diameter, separation)
    if op == "plan":
        return plan
    width = plan["upper_bits"]
    if width is None:
        raise ValueError("zero tolerance has no finite separated-similarity register")
    m, horizon, k = spec["symbols"], spec["horizon"], plan["upper_k"]
    length = horizon + k
    capacity = plan["upper_states"]
    config = {"family": "similarities", "symbols": m, "horizon": horizon, "rho": str(rho),
              "epsilon": str(_rational(spec["epsilon"], "epsilon")), "diameter": str(diameter),
              "separation": str(separation), **geometry, "version": 1, "width": width}
    if op == "start":
        return {"plan": plan, "state": {**config, "payload": 0}}
    if type(spec.get("version")) is not int or spec["version"] != 1 or type(spec.get("width")) is not int or spec["width"] != width:
        raise ValueError("invalid similarity register state")
    payload = _int(spec.get("payload"), "payload")
    if payload >= capacity:
        raise ValueError("similarity register payload exceeds capacity")
    # Consecutive ranks enumerate the empty word, then all one-symbol words,
    # then all two-symbol words, etc. The newest symbol is the low digit.
    elapsed = None
    if "time" in args:
        elapsed = _int(args["time"], "time", int(op == "step")) - int(op == "step")
        retained = min(elapsed, length)
        first = shorter_word_count(m, retained)
        if not first <= payload < m * first + 1:
            raise ValueError("time disagrees with the retained word length")
    if op == "step":
        symbol = _int(args.get("event"), "event")
        if symbol >= m:
            raise ValueError("event is outside the declared alphabet")
        if native is not None:
            rank = native.word_push(m, length, payload, symbol)
        else:
            rank = 1 + symbol + m * payload
            if rank >= capacity:
                block = m**length
                rank = shorter_word_count(m, length) + (rank - capacity) % block
        return {"state": {**config, "payload": rank}, "backend": "python" if native is None else "lean-word-push"}
    age = _int(args.get("age"), "age")
    if age > horizon or (elapsed is not None and age > elapsed):
        raise ValueError("age exceeds elapsed time or horizon")
    if payload < shorter_word_count(m, age):
        raise ValueError("age exceeds retained startup history")
    if native is not None:
        word = native.word_read(m, length, payload, age, k)
    else:
        rest = payload
        for _ in range(age):
            rest = (rest - 1) // m
        word = []
        while rest and len(word) < k:
            rest, symbol = divmod(rest - 1, m)
            word.append(symbol)
        word.reverse()
    full = payload >= shorter_word_count(m, length)
    exact = (elapsed is not None and elapsed - age <= k) or (not full and payload < shorter_word_count(m, age + k + 1))
    result = {"age": age, "symbols_chronological": word, "apply_to": "public_initial",
              "error_bound": _fraction(Fraction() if exact else diameter * rho**k),
              "backend": "python" if native is None else "lean-word-read"}
    if geometry:
        value = Fraction(geometry["initial"])
        for symbol in word:
            f = geometry["maps"][symbol]
            value = f["sign"] * rho * value + Fraction(f["offset"])
            if max(value.numerator.bit_length(), value.denominator.bit_length()) > MAX_NUMBER_BITS:
                raise ValueError("interval readout exceeds rational resource limit")
        result["value"] = _fraction(value)
    return result


def _indexed(args):
    n = _int(args.get("n"), "n", 1)
    bits = _int(args.get("bits"), "bits")
    if n > MAX_BITS or bits > MAX_BITS:
        raise ValueError("indexed recall parameters exceed resource limit")
    # Invert 1-h2(p) <= bits/n. Floating point is an approximation,
    # not a certified rounding of the information-theoretic inequality.
    if bits >= n:
        lower = 0.0
    elif bits == 0:
        lower = 0.5
    else:
        target = bits / n
        lo, hi = 0.0, 0.5
        for _ in range(64):
            p = (lo + hi) / 2
            entropy = -p * log2(p) - (1 - p) * log2(1 - p)
            if 1 - entropy > target:
                lo = p
            else:
                hi = p
        lower = (lo + hi) / 2
    answer = {"n": n, "bits": bits,
              "fano_error_lower_bound_numerical": lower,
              "fano_assumptions": ["independent fair source bits", "uniform independent query index",
                                   "query-independent memory with at most 2^bits states",
                                   "no uncounted history-dependent side information"],
              "exact": None}
    if n > 4:
        answer["exact_unavailable"] = "exact codebook search is limited to n <= 4"
        return answer
    words = range(1 << n)
    count = min(1 << min(bits, n), 1 << n)
    best = None
    for centers in combinations(words, count):
        distance = sum(min((word ^ center).bit_count() for center in centers) for word in words)
        if best is None or distance < best[0]:
            best = (distance, centers)
    distance, centers = best
    assignments = [min(centers, key=lambda center: ((word ^ center).bit_count(), center)) for word in words]
    answer["exact"] = {"average_error": _fraction(Fraction(distance, n * (1 << n))),
                       "centers": list(centers), "decoded_word_by_input": assignments,
                       "word_bit_order": "bit i is coordinate i",
                       "method": "exhaustive Hamming codebooks and nearest-center encoding"}
    return answer


def _resolution(args):
    rho = _rational(args.get("rho"), "rho")
    width = _int(args.get("width"), "width")
    probabilities = args.get("age_probabilities")
    if not 0 < rho < 1:
        raise ValueError("rho must be strictly between 0 and 1")
    if width > MAX_BITS or 2 * width * max(rho.numerator.bit_length(), rho.denominator.bit_length()) > MAX_NUMBER_BITS:
        raise ValueError("resolution exceeds rational resource limit")
    if not isinstance(probabilities, list) or not probabilities or len(probabilities) > MAX_BITS:
        raise ValueError("age_probabilities must be a nonempty bounded list")
    probs = [_rational(p, "age probability") for p in probabilities]
    if any(p < 0 for p in probs) or _bounded_sum(probs) != 1:
        raise ValueError("age probabilities must be nonnegative and sum to 1")
    error = [rho ** max(width - age, 0) / 2 for age in range(len(probs))]
    expected = _bounded_sum(p * e * e for p, e in zip(probs, error))
    return {"absolute_error_bounds": [_fraction(e) for e in error],
            "expected_squared_error_upper_bound": _fraction(expected),
            "capacity_bits": width, "exact_arithmetic": True,
            "assumptions": ["query age distribution is as supplied",
                            "each age with positive probability is valid at query time",
                            "binary recurrence starts at zero", "suffix register with midpoint readout"],
            "optimality_claimed": False}

def _state(value):
    if not isinstance(value, dict) or type(value.get("version")) is not int or value["version"] != 1:
        raise ValueError("invalid register state")
    config = {key: value.get(key) for key in ("family", "rho", "epsilon", "horizon", "stride")}
    family, rho, epsilon, horizon, stride = _config(config)
    plan = _plan(config)
    if (not plan["constructible"] or type(value.get("width")) is not int
            or value["width"] != plan["width_bits"] or value.get("stride") != stride):
        raise ValueError("invalid register state configuration")
    payload = _int(value.get("payload"), "payload")
    if payload.bit_length() > plan["width_bits"]:
        raise ValueError("payload exceeds register width")
    phase_bits = plan["resources"]["phase_bits"]
    if family == "phase" and payload & ((1 << phase_bits) - 1) >= stride:
        raise ValueError("invalid stored phase")
    return family, rho, epsilon, horizon, stride, plan, payload


def evaluate(op, args):
    """Public entry point. Use the native bit kernel when it is installed."""
    from . import bounded_engine
    native = bounded_engine if op in ("step", "query") and bounded_engine.executable().is_file() else None
    return run(op, args, native=native)


def _advance_binary(state, payload, events, elapsed, native):
    """Advance a register whose catalogue was validated at creation or by _state."""
    family, width, stride = state["family"], state["width"], state["stride"]
    phase_bits = (stride - 1).bit_length() if family == "phase" and width else 0
    phase = payload & ((1 << phase_bits) - 1)
    if family == "phase" and width and elapsed is not None and phase != elapsed % stride:
        raise ValueError("time disagrees with stored phase")
    samples = payload >> phase_bits
    sample_width = width - phase_bits
    mask = (1 << sample_width) - 1
    backend = "python"
    for time, event in enumerate(events, 1 + (elapsed or 0)):
        if type(event) is not int or event not in (0, 1):
            raise ValueError("event must be 0 or 1")
        if not width:
            continue
        if family == "phase":
            phase = (phase + 1) % stride
            if phase:
                continue
        elif family == "stride" and time % stride:
            continue
        if native is None:
            samples = ((samples << 1) | event) & mask
        else:
            samples = native.push(samples, sample_width, event)
            backend = "lean-push"
    return (samples << phase_bits) | phase, backend


def advance_stored(config, payload, events, elapsed, *, native=None):
    """Use the fixed catalogue of a persistent register for the whole write."""
    if config["family"] != "similarities":
        return _advance_binary(config, payload, events, elapsed, native)
    for time, event in enumerate(events, elapsed + 1):
        state = {**config, "payload": payload}
        result = _similarity_register("step", {"event": event, "time": time}, state, native)
        payload = result["state"]["payload"]
    return payload, result["backend"]


def run(op: str, args: dict, *, native=None) -> dict:
    """Plan, initialize, advance, or query a serializable packed register.

    Rationals are integer or fraction strings; returned rationals use integer
    numerator/denominator objects. `time` is the post-update time for step and
    current time for query. Only the public-clock sampler needs this argument.
    """
    if not isinstance(args, dict):
        raise ValueError("args must be an object")
    if op == "indexed":
        return _indexed(args)
    if op == "resolution":
        return _resolution(args)
    spec = args.get("state") if op in ("step", "query") else args
    if op in ("plan", "start", "step", "query") and isinstance(spec, dict) and spec.get("family") == "similarities":
        return _similarity_register(op, args, spec, native)
    if op == "plan":
        return _plan(args)
    if op == "start":
        family, rho, epsilon, horizon, stride = _config(args)
        plan = _plan(args)
        if not plan["constructible"]:
            raise ValueError("requested register cannot meet the tolerance")
        return {"state": {"version": 1, "family": family, "rho": str(rho),
                          "epsilon": str(epsilon), "horizon": horizon, "stride": stride,
                          "width": plan["width_bits"], "payload": 0}, "plan": plan}
    if op not in ("step", "query"):
        raise ValueError("op must be plan, start, step, query, indexed, or resolution")
    state = args.get("state")
    family, rho, _, horizon, stride, plan, payload = _state(state)
    needs_clock = plan["resources"]["public_clock_for_update_or_read"]
    time = _int(args.get("time"), "time", 1 if op == "step" else 0) if needs_clock or "time" in args else None
    if op == "step":
        elapsed = None if time is None else time - 1
        payload, backend = _advance_binary(state, payload, (args.get("event"),), elapsed, native)
        return {"state": {**state, "payload": payload}, "backend": backend}
    phase_bits = plan["resources"]["phase_bits"]
    mask = (1 << phase_bits) - 1
    if family == "phase" and plan["width_bits"]:
        phase = payload & mask
        if time is not None and phase != time % stride:
            raise ValueError("time disagrees with stored phase")
        samples = payload >> phase_bits
    else:
        samples = payload
    age = _int(args.get("age"), "age")
    if age > horizon or (time is not None and age > time):
        raise ValueError("age exceeds elapsed time or horizon")
    backend = "python"
    if not plan["width_bits"]:
        return {"value": _fraction(Fraction(1, 2)), "error_bound": plan["error_bound"], "age": age, "backend": backend}
    if family == "full":
        k = plan["tail_bits"]
        if native is not None:
            result = native.midpoint_rational(payload, k, rho.numerator, rho.denominator, offset=age)
            backend = "lean-rational-midpoint"
        else:
            result = Fraction(1, 2)
            for i in range(k - 1, -1, -1):
                result = rho * result + (1 - rho) * ((payload >> (age + i)) & 1)
    else:
        phase = (time % stride) if family == "stride" else (payload & mask)
        index = (age + stride - 1 - phase) // stride
        if native is None:
            bit = (samples >> index) & 1
        else:
            bit = native.read_bits(samples, [index])[0]
            backend = "lean-bit/python-rational"
        weight = (1 - rho) * rho ** (stride - 1)
        result = (1 + weight if bit else 1 - weight) / 2
    return {"value": _fraction(result), "error_bound": plan["error_bound"], "age": age, "backend": backend}
