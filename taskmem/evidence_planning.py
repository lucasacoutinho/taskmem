"""Finite, explicitly supplied evidence models and restricted decision problems.

All probability and decision arithmetic is rational; logarithms use binary64.
Source IDs identify coordinates in each world's ``sources`` mapping. The model
is an input to the calculation, not a claim that observations are true.
"""
from fractions import Fraction
from functools import lru_cache
import json
import math
import re


def _number(value, name):
    if isinstance(value, bool) or not isinstance(value, (int, float, str)):
        raise ValueError(f"{name} must be a finite rational number")
    if isinstance(value, int) and value.bit_length() > 2048:
        raise ValueError(f"{name} exceeds numeric limits")
    if isinstance(value, float) and not math.isfinite(value):
        raise ValueError(f"{name} must be a finite rational number")
    raw = str(value)
    if len(raw) > 256:
        raise ValueError(f"{name} exceeds numeric limits")
    exponent = re.search(r"[eE]([+-]?\d+)$", raw)
    if exponent and (len(exponent.group(1).lstrip("+-")) > 3 or abs(int(exponent.group(1))) > 300):
        raise ValueError(f"{name} exceeds numeric limits")
    if not re.fullmatch(r"[+-]?(?:(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?|[0-9]+/[0-9]+)", raw, re.ASCII):
        raise ValueError(f"{name} must be a finite rational number")
    try:
        x = Fraction(raw)
    except (ValueError, ZeroDivisionError, OverflowError) as exc:
        raise ValueError(f"{name} must be a finite rational number") from exc
    return x


def _nonnegative(value, name):
    x = _number(value, name)
    if x < 0:
        raise ValueError(f"{name} must be nonnegative")
    return x


def _integer(value, name, maximum, minimum=0):
    if isinstance(value, bool) or not isinstance(value, int) or not minimum <= value <= maximum:
        raise ValueError(f"{name} must be an integer between {minimum} and {maximum}")
    return value


def _atom(value):
    if not (value is None or isinstance(value, (str, bool, int))):
        raise ValueError("targets, queries and observations must be JSON scalars (null, boolean, integer or string)")
    if isinstance(value, str) and len(value) > 4096:
        raise ValueError("JSON scalar strings must have at most 4096 characters")
    if type(value) is int and value.bit_length() > 2048:
        raise ValueError("JSON scalar integers exceed numeric limits")
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def _fraction(x):
    return str(x)


def _ids(ids, available, name):
    if not isinstance(ids, list) or len(ids) > len(available) or any(not isinstance(i, str) for i in ids):
        raise ValueError(f"{name} must be a list of source IDs")
    if len(set(ids)) != len(ids) or not set(ids) <= available:
        raise ValueError(f"{name} contains duplicate or unknown source IDs")
    return tuple(ids)


class _Model:
    def __init__(self, args):
        worlds = args.get("worlds")
        if not isinstance(worlds, list) or not 1 <= len(worlds) <= 128:
            raise ValueError("worlds must contain 1 to 128 worlds")
        self.worlds = []
        self.targets = {}
        source_keys = None
        for w in worlds:
            if not isinstance(w, dict) or "weight" not in w or "target" not in w or not isinstance(w.get("sources"), dict):
                raise ValueError("each world needs weight, target and sources")
            weight = _nonnegative(w["weight"], "weight")
            t = _atom(w["target"])
            q = _atom(w.get("query"))
            sources = w["sources"]
            if any(not isinstance(k, str) or not k or len(k) > 128 for k in sources):
                raise ValueError("source IDs must be nonempty strings")
            keys = set(sources)
            if source_keys is None:
                source_keys = keys
            if keys != source_keys or len(keys) > 12:
                raise ValueError("worlds must have the same at most 12 source IDs")
            self.targets[t] = w["target"]
            self.worlds.append((weight, t, q, {k: _atom(v) for k, v in sources.items()}))
        if sum(w[0] for w in self.worlds) != 1:
            raise ValueError("world weights must sum exactly to one")
        self.sources = source_keys
        raw_actions = args.get("actions")
        if raw_actions is None:
            self.actions = [(t, {y: Fraction(t != y) for y in self.targets}) for t in self.targets]
            self.action_values = dict(self.targets)
        else:
            if not isinstance(raw_actions, list) or not 1 <= len(raw_actions) <= 64:
                raise ValueError("actions must contain 1 to 64 actions")
            self.actions, self.action_values = [], {}
            for action in raw_actions:
                if not isinstance(action, dict) or "id" not in action or not isinstance(action.get("losses"), list):
                    raise ValueError("each action needs id and losses")
                a = _atom(action["id"])
                if a in self.action_values:
                    raise ValueError("duplicate action ID")
                losses = {}
                for item in action["losses"]:
                    if not isinstance(item, dict) or "target" not in item or "loss" not in item:
                        raise ValueError("losses need target and loss")
                    t = _atom(item["target"])
                    if t in losses or t not in self.targets:
                        raise ValueError("duplicate or unknown target in losses")
                    losses[t] = _nonnegative(item["loss"], "loss")
                if set(losses) != set(self.targets):
                    raise ValueError("each action needs one loss for every target")
                self.actions.append((a, losses))
                self.action_values[a] = action["id"]
        self.unit = args.get("loss_unit", "loss")
        if not isinstance(self.unit, str) or not self.unit:
            raise ValueError("loss_unit must be a nonempty string")

    def groups(self, indices, ids, include_query=True):
        result = {}
        for i in indices:
            _, _, q, sources = self.worlds[i]
            key = ((q,) if include_query else ()) + tuple(sources[s] for s in ids)
            result.setdefault(key, []).append(i)
        return result

    def mass(self, indices):
        return sum((self.worlds[i][0] for i in indices), Fraction())

    def posterior(self, indices):
        mass = self.mass(indices)
        if not mass:
            raise ValueError("observations have zero probability")
        return {t: sum((self.worlds[i][0] for i in indices if self.worlds[i][1] == t), Fraction()) / mass
                for t in self.targets}

    def decision(self, indices):
        posterior = self.posterior(indices)
        risks = [(sum((posterior[t] * loss[t] for t in self.targets), Fraction()), a)
                 for a, loss in self.actions]
        risk = min(v for v, _ in risks)
        best = next(a for v, a in risks if v == risk)
        return risk, best, posterior, risks

    def active(self, args, allow_empty=False):
        observed = args.get("observed", {})
        if not isinstance(observed, dict) or not set(observed) <= self.sources:
            raise ValueError("observed must map known source IDs to values")
        values = {k: _atom(v) for k, v in observed.items()}
        query = _atom(args["query"]) if "query" in args else None
        selected = tuple(i for i, (_, _, q, src) in enumerate(self.worlds)
                         if (query is None or q == query) and all(src[k] == v for k, v in values.items()))
        if not self.mass(selected) and not allow_empty:
            raise ValueError("observations have zero probability")
        return selected, set(observed)


def _decision(args):
    model = _Model(args)
    active, observed = model.active(args)
    ids = _ids(args.get("source_ids", []), model.sources, "source_ids")
    groups = model.groups(active, ids)
    mass = model.mass(active)
    output = []
    risk_total = Fraction()
    for key, indices in groups.items():
        group_mass = model.mass(indices)
        if not group_mass:
            continue
        risk, action, posterior, risks = model.decision(indices)
        risk_total += group_mass / mass * risk
        output.append({"query": json.loads(key[0]), "observations": {s: json.loads(v) for s, v in zip(ids, key[1:])},
                       "probability": _fraction(group_mass / mass),
                       "posterior": [{"target": model.targets[t], "probability": _fraction(p)} for t, p in posterior.items()],
                       "action": model.action_values[action], "risk": _fraction(risk),
                       "action_risks": [{"action": model.action_values[a], "risk": _fraction(v)} for v, a in risks]})
    return {"risk": _fraction(risk_total), "loss_unit": model.unit, "groups": output}


def _acquire(args):
    model = _Model(args)
    active, observed = model.active(args)
    if "query" not in args and len({model.worlds[i][2] for i in active if model.worlds[i][0]}) > 1:
        raise ValueError("acquire requires a fixed query when worlds have multiple queries")
    sources = args.get("sources")
    if not isinstance(sources, list) or len(sources) > 10:
        raise ValueError("sources must be a list of at most 10 acquisition options")
    options = []
    for item in sources:
        if not isinstance(item, dict) or not isinstance(item.get("id"), str) or item["id"] not in model.sources or item["id"] in observed:
            raise ValueError("each acquisition needs an unobserved source ID")
        options.append((item["id"], _nonnegative(item.get("cost"), "cost"),
                        _integer(item.get("budget"), "source budget", 100, 1)))
    if len({s[0] for s in options}) != len(options):
        raise ValueError("duplicate acquisition source")
    budget = _integer(args.get("budget"), "budget", 100)

    @lru_cache(None)
    def solve(indices, remaining, b):
        risk, action, _, _ = model.decision(indices)
        best = (risk, {"stop": True, "action": model.action_values[action], "risk": _fraction(risk)})
        mass = model.mass(indices)
        for j in remaining:
            source, cost, consumption = options[j]
            if consumption > b:
                continue
            groups = model.groups(indices, (source,), include_query=False)
            children = []
            total = cost
            for key, child in groups.items():
                child_mass = model.mass(child)
                if not child_mass:
                    continue
                value, policy = solve(tuple(child), tuple(k for k in remaining if k != j), b - consumption)
                probability = child_mass / mass
                total += probability * value
                children.append({"observation": json.loads(key[0]), "probability": _fraction(probability), "policy": policy})
            if total < best[0]:
                best = (total, {"stop": False, "source_id": source, "cost": _fraction(cost),
                                "budget_used": consumption, "branches": children})
        return best
    value, policy = solve(active, tuple(range(len(options))), budget)
    return {"expected_total_loss": _fraction(value), "loss_unit": model.unit,
            "budget_unit": args.get("budget_unit", "budget"), "policy": policy}


def _entropy(model, ids):
    total = 0.0
    indices = range(len(model.worlds))
    for group in model.groups(indices, ids).values():
        mass = model.mass(group)
        if not mass:
            continue
        for probability in model.posterior(group).values():
            if probability:
                total -= float(mass * probability) * (math.log2(probability.numerator) - math.log2(probability.denominator))
    return total


def _log_loss(args):
    model = _Model(args)
    stages = args.get("stages")
    if not isinstance(stages, dict) or set(stages) != {"history", "admitted", "evidence", "context"}:
        raise ValueError("stages must contain history, admitted, evidence and context")
    names = ("history", "admitted", "evidence", "context")
    views = [_ids(stages[name], model.sources, name) for name in names]
    if any(not set(views[i + 1]) <= set(views[i]) for i in range(3)):
        raise ValueError("each later stage must be a subset of the previous stage")
    entropies = [_entropy(model, v) for v in views]
    reader = args.get("reader")
    reader_loss = entropies[-1]
    divergence = 0.0
    if reader is not None:
        if not isinstance(reader, list):
            raise ValueError("reader must be a list of context distributions")
        table = {}
        for row in reader:
            if not isinstance(row, dict) or not isinstance(row.get("context"), dict) or set(row["context"]) != set(views[-1]) or not isinstance(row.get("probabilities"), list):
                raise ValueError("reader rows need context, query and probabilities")
            key = (_atom(row.get("query")),) + tuple(_atom(row["context"][s]) for s in views[-1])
            if key in table:
                raise ValueError("duplicate reader context")
            dist = {}
            for item in row["probabilities"]:
                if not isinstance(item, dict) or "target" not in item or "probability" not in item:
                    raise ValueError("reader probabilities need target and probability")
                t = _atom(item["target"])
                if t in dist or t not in model.targets:
                    raise ValueError("duplicate or unknown reader target")
                dist[t] = _nonnegative(item["probability"], "reader probability")
            if set(dist) != set(model.targets) or sum(dist.values()) != 1:
                raise ValueError("reader distribution must cover targets and sum to one")
            table[key] = dist
        reader_loss = 0.0
        for key, indices in model.groups(range(len(model.worlds)), views[-1]).items():
            if not model.mass(indices):
                continue
            if key not in table:
                raise ValueError("missing reader distribution for a supported context")
            for i in indices:
                weight, target, _, _ = model.worlds[i]
                if not weight:
                    continue
                probability = table[key][target]
                if not probability:
                    raise ValueError("reader assigns zero probability to a supported target; log loss is infinite")
                reader_loss -= float(weight) * (math.log2(probability.numerator) - math.log2(probability.denominator))
        divergence = reader_loss - entropies[-1]
    terms = [entropies[i + 1] - entropies[i] for i in range(3)]
    return {"unit": "bits", "precision": "IEEE 754 binary64; logarithms and sums are approximate",
            "conditional_entropies": dict(zip(names, entropies)), "reader_loss": reader_loss,
            "admission_loss": terms[0], "acquisition_loss": terms[1], "context_loss": terms[2],
            "reader_divergence": divergence, "excess_loss": reader_loss - entropies[0]}


def _frontier(args):
    budget = _integer(args.get("budget"), "budget", 500)
    seen = set()
    def visit(node):
        if not isinstance(node, dict) or not isinstance(node.get("id"), str) or not node["id"] or node["id"] in seen:
            raise ValueError("tree nodes need unique nonempty IDs")
        seen.add(node["id"])
        if len(seen) > 128:
            raise ValueError("tree must contain at most 128 nodes")
        cost = _integer(node.get("cost"), "node cost", 500)
        loss = _nonnegative(node.get("loss"), "node loss")
        children = node.get("children", [])
        if not isinstance(children, list) or len(children) not in (0, 2):
            raise ValueError("a node must have zero or two children")
        choices = {cost: (loss, (node["id"],))} if cost <= budget else {}
        if children:
            left, right = (visit(c) for c in children)
            for lc, (ll, ln) in left.items():
                for rc, (rl, rn) in right.items():
                    c = lc + rc
                    candidate = (ll + rl, ln + rn)
                    if c <= budget and (c not in choices or candidate < choices[c]):
                        choices[c] = candidate
        return choices
    if ("tree" in args) == ("trees" in args):
        raise ValueError("supply exactly one of tree or trees")
    trees = args.get("trees", [args.get("tree")])
    if not isinstance(trees, list) or not 1 <= len(trees) <= 128:
        raise ValueError("trees must contain 1 to 128 roots")
    options = {0: (Fraction(), ())}
    for tree in trees:
        choices = visit(tree)
        combined = {}
        for c1, (loss1, nodes1) in options.items():
            for c2, (loss2, nodes2) in choices.items():
                cost = c1 + c2
                candidate = (loss1 + loss2, nodes1 + nodes2)
                if cost <= budget and (cost not in combined or candidate < combined[cost]):
                    combined[cost] = candidate
        options = combined
    if not options:
        raise ValueError("no feasible frontier for budget")
    cost, (loss, nodes) = min(options.items(), key=lambda item: (item[1][0], item[0], item[1][1]))
    return {"nodes": list(nodes), "cost": cost, "loss": _fraction(loss),
            "budget_unit": args.get("budget_unit", "budget"), "loss_unit": args.get("loss_unit", "loss")}


def _source_cover(args):
    """Optimize an explicitly additive catalogue with unique source charging."""
    sources = args.get("sources")
    views = args.get("views")
    if not isinstance(sources, list) or not 1 <= len(sources) <= 32:
        raise ValueError("sources must contain 1 to 32 sources")
    if not isinstance(views, list) or not 1 <= len(views) <= 16:
        raise ValueError("views must contain 1 to 16 views")
    source_index, source_cost, target = {}, [], 0
    for item in sources:
        if not isinstance(item, dict) or not isinstance(item.get("id"), str) or not 0 < len(item["id"]) <= 128:
            raise ValueError("sources need nonempty IDs of at most 128 characters")
        if item["id"] in source_index:
            raise ValueError("duplicate source ID")
        required = item.get("required", True)
        if type(required) is not bool:
            raise ValueError("source required must be a boolean")
        source_index[item["id"]] = len(source_cost)
        if required:
            target |= 1 << len(source_cost)
        source_cost.append(_nonnegative(item.get("cost"), "source cost"))
    if not target:
        raise ValueError("at least one source must be required")
    names, rows = [], []
    for view in views:
        if not isinstance(view, dict) or not isinstance(view.get("id"), str) or not 0 < len(view["id"]) <= 128:
            raise ValueError("views need nonempty IDs of at most 128 characters")
        if view["id"] in names:
            raise ValueError("duplicate view ID")
        ids = _ids(view.get("sources"), set(source_index), "view sources")
        if not ids:
            raise ValueError("each view must cover at least one source")
        names.append(view["id"])
        rows.append((sum(1 << source_index[i] for i in ids),
                     _nonnegative(view.get("cost", 0), "view cost"),
                     _nonnegative(view.get("loss"), "view loss")))
    budget = _nonnegative(args.get("budget"), "budget")
    allow_overlap = args.get("allow_overlap", True)
    if type(allow_overlap) is not bool:
        raise ValueError("allow_overlap must be a boolean")
    conflicts = args.get("conflicts", [])
    if not isinstance(conflicts, list) or len(conflicts) > 120:
        raise ValueError("conflicts must be a list of view-ID pairs")
    excluded = [0] * len(rows)
    for pair in conflicts:
        if not isinstance(pair, list) or len(pair) != 2 or any(not isinstance(x, str) or x not in names for x in pair) or pair[0] == pair[1]:
            raise ValueError("each conflict must contain two distinct known view IDs")
        a, b = (names.index(x) for x in pair)
        excluded[a] |= 1 << b
        excluded[b] |= 1 << a
    best = None

    def search(i, covered, selected, cost, loss, overhead):
        nonlocal best
        if cost > budget or (best is not None and loss > best[0][0]):
            return
        if i == len(rows):
            if covered & target == target:
                chosen = tuple(names[j] for j in range(len(names)) if selected & (1 << j))
                key = (loss, cost, chosen)
                if best is None or key < best[0]:
                    best = (key, covered, overhead)
            return
        search(i + 1, covered, selected, cost, loss, overhead)
        mask, view_cost, view_loss = rows[i]
        if selected & excluded[i] or (not allow_overlap and mask & covered):
            return
        new_sources = mask & ~covered
        incremental = sum((source_cost[j] for j in range(len(sources)) if new_sources & (1 << j)), Fraction())
        search(i + 1, covered | mask, selected | (1 << i), cost + view_cost + incremental,
               loss + view_loss, overhead + view_cost)

    search(0, 0, 0, Fraction(), Fraction(), Fraction())
    if best is None:
        return {"feasible": False}
    (loss, cost, selected), covered, overhead = best
    return {"feasible": True, "views": list(selected), "sources": [s["id"] for i, s in enumerate(sources) if covered & (1 << i)],
            "cost": _fraction(cost), "source_cost": _fraction(cost - overhead),
            "view_cost": _fraction(overhead), "loss": _fraction(loss),
            "assumptions": "Each source is charged once; view overhead and loss are additive even for overlapping views. This is a finite supplied catalogue."}


def _tabular_decision_bound(args):
    """Derive uniform errors and finite-horizon regret for explicit models."""
    if set(args) - {"process", "abstract", "state_map", "horizon", "reward_unit"}:
        raise ValueError("tabular mode cannot be mixed with declared error constants or discount")
    if not all(key in args for key in ("process", "abstract", "state_map", "horizon")):
        raise ValueError("tabular mode requires process, abstract, state_map and horizon")
    horizon = _integer(args["horizon"], "horizon", 32)
    common_denominator = 1

    def number(value, name):
        nonlocal common_denominator
        result = _nonnegative(value, name)
        if result.numerator.bit_length() > 128:
            raise ValueError("tabular input numerator exceeds 128 bits")
        common_denominator = math.lcm(common_denominator, result.denominator)
        if common_denominator.bit_length() > 96:
            raise ValueError("tabular input common denominator exceeds 96 bits")
        return result

    def model(raw, name):
        if not isinstance(raw, dict) or set(raw) != {"rewards", "transitions"}:
            raise ValueError(f"{name} must contain rewards and transitions")
        rewards, transitions = raw["rewards"], raw["transitions"]
        if not isinstance(rewards, list) or not 1 <= len(rewards) <= 24:
            raise ValueError(f"{name} must have 1 to 24 states")
        if not isinstance(rewards[0], list) or not 1 <= len(rewards[0]) <= 12:
            raise ValueError(f"{name} must have 1 to 12 actions")
        states, actions = len(rewards), len(rewards[0])
        if not isinstance(transitions, list) or len(transitions) != states:
            raise ValueError(f"{name} transitions must match the state count")
        parsed_rewards, parsed_transitions = [], []
        for reward_row, transition_row in zip(rewards, transitions):
            if not isinstance(reward_row, list) or len(reward_row) != actions:
                raise ValueError(f"{name} rewards must be rectangular")
            if not isinstance(transition_row, list) or len(transition_row) != actions:
                raise ValueError(f"{name} transitions must match the action count")
            parsed_rewards.append([number(x, "reward") for x in reward_row])
            rows = []
            for distribution in transition_row:
                if not isinstance(distribution, list) or len(distribution) != states:
                    raise ValueError(f"{name} transition must match the state count")
                row = [number(x, "transition probability") for x in distribution]
                if sum(row) != 1:
                    raise ValueError("transition probabilities must sum to one")
                rows.append(row)
            parsed_transitions.append(rows)
        return parsed_rewards, parsed_transitions, states, actions

    true_rewards, true_transitions, n, action_count = model(args["process"], "process")
    abstract_rewards, abstract_transitions, m, abstract_actions = model(args["abstract"], "abstract")
    if action_count != abstract_actions:
        raise ValueError("models must have the same action count")
    mapping = args["state_map"]
    if not isinstance(mapping, list) or len(mapping) != n:
        raise ValueError("state_map must have one abstract state per process state")
    mapping = [_integer(x, "abstract state", m - 1) for x in mapping]

    reward_max = max(max(row) for row in true_rewards + abstract_rewards)
    reward_error = max(abs(true_rewards[s][a] - abstract_rewards[mapping[s]][a])
                       for s in range(n) for a in range(action_count))
    transition_error = Fraction()
    for s in range(n):
        for a in range(action_count):
            mapped = [Fraction() for _ in range(m)]
            for successor, probability in enumerate(true_transitions[s][a]):
                mapped[mapping[successor]] += probability
            tv = sum((abs(x - y) for x, y in zip(mapped, abstract_transitions[mapping[s]][a])), Fraction()) / 2
            transition_error = max(transition_error, tv)

    true_value, abstract_value, lifted_value = [Fraction()] * n, [Fraction()] * m, [Fraction()] * n
    true_policy, abstract_policy = [], []
    for _ in range(horizon):
        def optimize(rewards, transitions, value):
            values, policy = [], []
            for state, row in enumerate(rewards):
                choices = [reward + sum((p * v for p, v in zip(transitions[state][a], value)), Fraction())
                           for a, reward in enumerate(row)]
                best = max(choices)
                values.append(best)
                policy.append(choices.index(best))
            return values, policy

        next_abstract, abstract_actions_at_step = optimize(abstract_rewards, abstract_transitions, abstract_value)
        next_true, true_actions_at_step = optimize(true_rewards, true_transitions, true_value)
        next_lifted = []
        for state in range(n):
            action = abstract_actions_at_step[mapping[state]]
            next_lifted.append(true_rewards[state][action] +
                               sum((p * v for p, v in zip(true_transitions[state][action], lifted_value)), Fraction()))
        true_value, abstract_value, lifted_value = next_true, next_abstract, next_lifted
        true_policy.append(true_actions_at_step)
        abstract_policy.append(abstract_actions_at_step)
    true_policy.reverse()
    abstract_policy.reverse()
    regrets = [x - y for x, y in zip(true_value, lifted_value)]
    worst = max(regrets)
    bound = _decision_bound({"reward_max": _fraction(reward_max), "reward_error": _fraction(reward_error),
                             "transition_tv": _fraction(transition_error), "horizon": horizon,
                             "reward_unit": args.get("reward_unit", "reward")})
    return {**bound, "reward_max": _fraction(reward_max), "reward_error": _fraction(reward_error),
            "transition_tv": _fraction(transition_error), "horizon": horizon,
            "states": [{"state": s, "abstract_state": mapping[s], "optimal_value": _fraction(true_value[s]),
                        "abstract_value": _fraction(abstract_value[mapping[s]]),
                        "lifted_value": _fraction(lifted_value[s]), "regret": _fraction(regrets[s])}
                       for s in range(n)],
            "worst_regret": _fraction(worst), "witness_state": regrets.index(worst),
            "true_policy": true_policy, "abstract_policy": abstract_policy,
            "policy_order": "chronological; each row gives the action at each state, ties choose the lowest action index",
            "assumptions": "The supplied tabular models, common action set, observable mapped successor, and zero terminal values define the comparison."}


def _decision_bound(args):
    if any(key in args for key in ("process", "abstract", "state_map")):
        return _tabular_decision_bound(args)
    reward = _nonnegative(args.get("reward_max"), "reward_max")
    er = _nonnegative(args.get("reward_error"), "reward_error")
    ep = _nonnegative(args.get("transition_tv"), "transition_tv")
    if ep > 1:
        raise ValueError("transition_tv must not exceed one")
    if "horizon" in args:
        if "discount" in args:
            raise ValueError("choose horizon or discount")
        horizon = _integer(args["horizon"], "horizon", 1000000)
        discrepancy = horizon * er + reward * ep * horizon * (horizon - 1) / 2
    else:
        gamma = _nonnegative(args.get("discount"), "discount")
        if gamma >= 1:
            raise ValueError("discount must be less than one")
        discrepancy = er / (1 - gamma) + gamma * reward * ep / (1 - gamma) ** 2
    return {"value_discrepancy_bound": _fraction(discrepancy), "policy_regret_bound": _fraction(2 * discrepancy),
            "reward_unit": args.get("reward_unit", "reward"),
            "assumptions": "Uniform reward and transition errors, common actions and a causal recursive abstraction are required."}



def _refine(args):
    """Enumerate targets compatible with deterministic observations of source IDs."""
    model = _Model(args)
    allow_inconsistent = args.get("allow_inconsistent", False)
    if type(allow_inconsistent) is not bool:
        raise ValueError("allow_inconsistent must be a boolean")
    active, observed = model.active(args, allow_empty=allow_inconsistent)
    answers = [model.targets[t] for t in model.targets if any(model.worlds[i][1] == t for i in active)]
    certificate = {"status": "singleton" if len(answers) == 1 else "multiple" if answers else "inconsistent",
                   "certified": len(answers) == 1,
                   "answer": answers[0] if len(answers) == 1 else None,
                   "assumptions": "The supplied compatible worlds must include the actual history, and their targets must follow the declared task semantics."}
    if not model.mass(active):
        return {"status": "zero_probability" if active else "inconsistent",
                "compatible_worlds": len(active), "positive_weight_worlds": 0,
                "observation_probability": "0",
                "answers": answers, "answer_certificate": certificate,
                "posterior": None, "risk": None, "action": None, "loss_unit": model.unit,
                "soundness": "Compatibility depends on the supplied worlds and observations; posterior is undefined at zero probability."}
    prior_args = {**args, "observed": {}}
    prior, _ = model.active(prior_args)
    prior_risk, _, prior_posterior, _ = model.decision(prior)
    risk, action, posterior, _ = model.decision(active)
    return {"compatible_worlds": len(active), "positive_weight_worlds": sum(model.worlds[i][0] > 0 for i in active),
            "observation_probability": _fraction(model.mass(active) / model.mass(prior)),
            "answers": answers, "answer_certificate": certificate,
            "posterior": [{"target": model.targets[t], "probability": _fraction(p)} for t, p in posterior.items()],
            "prior_posterior": [{"target": model.targets[t], "probability": _fraction(p)} for t, p in prior_posterior.items()],
            "risk": _fraction(risk), "prior_risk": _fraction(prior_risk),
            "action": model.action_values[action], "loss_unit": model.unit,
            "soundness": "Answers are compatible with the supplied worlds; soundness depends on the model and observations."}


def _tolerance(args):
    """Find the cheapest set of exact reads under an additive residual certificate."""
    groups = args.get("groups")
    if not isinstance(groups, list) or len(groups) > 16:
        raise ValueError("groups must contain at most 16 source groups")
    tolerance = _nonnegative(args.get("tolerance"), "tolerance")
    entries = []
    for item in groups:
        if not isinstance(item, dict) or not isinstance(item.get("id"), str) or not item["id"]:
            raise ValueError("groups need nonempty string IDs")
        entries.append((item["id"], _nonnegative(item.get("cost"), "cost"),
                        _nonnegative(item.get("error_bound"), "error_bound")))
    if len({x[0] for x in entries}) != len(entries):
        raise ValueError("duplicate group ID")
    base_error = sum((x[2] for x in entries), Fraction())
    best = None
    for mask in range(1 << len(entries)):
        chosen = [entry for i, entry in enumerate(entries) if mask & (1 << i)]
        cost = sum((entry[1] for entry in chosen), Fraction())
        remaining = base_error - sum((entry[2] for entry in chosen), Fraction())
        if remaining <= tolerance:
            candidate = (cost, tuple(entry[0] for entry in chosen), remaining)
            if best is None or candidate < best:
                best = candidate
    return {"read_groups": list(best[1]), "cost": _fraction(best[0]), "residual_bound": _fraction(best[2]),
            "tolerance": _fraction(tolerance), "cost_unit": args.get("cost_unit", "cost"),
            "error_unit": args.get("error_unit", "error"),
            "assumptions": "Supplied nonnegative group bounds are additive; an exact read removes its group bound."}


def _robust_reader(args):
    """Compute worst-case regret over the convex hull of supplied posteriors."""
    raw_vertices = args.get("vertices")
    if not isinstance(raw_vertices, list) or not 1 <= len(raw_vertices) <= 128:
        raise ValueError("vertices must contain 1 to 128 posterior vectors")
    vertices = []
    for row in raw_vertices:
        if not isinstance(row, list) or not 1 <= len(row) <= 128:
            raise ValueError("each posterior must have 1 to 128 coordinates")
        posterior = [_nonnegative(value, "posterior probability") for value in row]
        if sum(posterior) != 1:
            raise ValueError("each posterior must sum to one")
        if vertices and len(posterior) != len(vertices[0]):
            raise ValueError("posterior dimensions must match")
        vertices.append(posterior)

    raw_actions = args.get("actions")
    if not isinstance(raw_actions, list) or not 1 <= len(raw_actions) <= 64:
        raise ValueError("actions must contain 1 to 64 actions")
    actions, seen = [], set()
    for action in raw_actions:
        if not isinstance(action, dict) or "id" not in action:
            raise ValueError("each action needs an id and losses")
        key = _atom(action["id"])
        if key in seen:
            raise ValueError("action IDs must be unique")
        seen.add(key)
        losses = action.get("losses")
        if not isinstance(losses, list) or len(losses) != len(vertices[0]):
            raise ValueError("action losses must match posterior dimensions")
        actions.append((action["id"], key, [_nonnegative(x, "action loss") for x in losses]))
    tolerance = _nonnegative(args.get("tolerance"), "tolerance")
    requested = _atom(args["action"]) if "action" in args else None
    if requested is not None and requested not in seen:
        raise ValueError("requested action is not in actions")

    risks = [[sum((p * loss for p, loss in zip(vertex, losses)), Fraction())
              for vertex in vertices] for _, _, losses in actions]
    bayes = [min(risk[j] for risk in risks) for j in range(len(vertices))]
    regrets = [[risk - optimum for risk, optimum in zip(row, bayes)] for row in risks]
    max_regrets = [max(row) for row in regrets]
    max_risks = [max(row) for row in risks]
    minimax = min(range(len(actions)), key=lambda i: max_regrets[i])
    risk_minimax = min(range(len(actions)), key=lambda i: max_risks[i])
    selected = minimax if requested is None else next(i for i, action in enumerate(actions) if action[1] == requested)
    return {"actions": [{"id": action[0], "max_regret": _fraction(max_regrets[i]),
                         "regret_vertex": regrets[i].index(max_regrets[i]),
                         "max_risk": _fraction(max_risks[i]), "risk_vertex": risks[i].index(max_risks[i])}
                        for i, action in enumerate(actions)],
            "minimax_action": actions[minimax][0], "minimax_regret": _fraction(max_regrets[minimax]),
            "minimax_risk_action": actions[risk_minimax][0],
            "selected_action": actions[selected][0], "selected_regret": _fraction(max_regrets[selected]),
            "tolerance": _fraction(tolerance), "certified": max_regrets[selected] <= tolerance,
            "assumptions": "Certificate requires the actual full-history posterior to lie in the convex hull of supplied vertices and the supplied losses to apply."}


def run(op: str, args: dict) -> dict:
    """Evaluate a bounded finite model; invalid inputs raise ValueError."""
    if not isinstance(args, dict):
        raise ValueError("args must be an object")
    functions = {"decision": _decision, "acquire": _acquire, "log_loss": _log_loss,
                 "frontier": _frontier, "source_cover": _source_cover, "decision_bound": _decision_bound,
                 "refine": _refine, "tolerance": _tolerance, "robust_reader": _robust_reader}
    if not isinstance(op, str) or op not in functions:
        raise ValueError("unknown evidence operation")
    return functions[op](args)
