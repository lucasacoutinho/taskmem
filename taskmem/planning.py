"""Finite catalogue optimization and conditional exponential rate allocation.

``joint_plans`` enumerates view subsets and optimizes whole-plan mixtures exactly.
Every plan supplies its context use for every branch. Costs and masses are
nonnegative integers or rational strings. Query masses must sum to one.
``rate_allocation`` minimizes sum(weight * amplitude * 2**-rate); the model is
an assumption, not an empirical error certificate.
"""
from fractions import Fraction
from itertools import product
import heapq
import math

from .theory_numbers import array, integer, json_numbers, nonnegative


_MAX_VIEWS = 10
_MAX_QUERIES = 16
_MAX_PLANS = 32
_MAX_ENUMERATED_CHOICES = 200_000


def _object(value, name):
    if not isinstance(value, dict):
        raise ValueError(f"{name} must be an object")
    return value


def _name(value, name):
    if not isinstance(value, str) or not value or len(value) > 128:
        raise ValueError(f"{name} must be a nonempty string of at most 128 characters")
    return value


def _boolean(value, name):
    if type(value) is not bool:
        raise ValueError(f"{name} must be a boolean")
    return value


def _unique(items, name):
    if len(set(items)) != len(items):
        raise ValueError(f"{name} must be unique")


def _hull(plans):
    # Sort by read, retain the best loss for equal read, then discard dominated
    # points and build the lower convex hull. IDs resolve exact ties stably.
    ordered = sorted(plans, key=lambda p: (p['read'], p['loss'], p['id']))
    points = []
    for p in ordered:
        if points and p['read'] == points[-1]['read']:
            continue
        if points and p['loss'] >= points[-1]['loss']:
            continue
        while len(points) >= 2:
            a, b = points[-2:]
            if ((b['loss'] - a['loss']) * (p['read'] - b['read'])
                    < (p['loss'] - b['loss']) * (b['read'] - a['read'])):
                break
            points.pop()
        points.append(p)
    return points


def _mixed(available, masses, read_cap):
    hulls = [_hull(plans) for plans in available]
    positions = [0] * len(hulls)
    mixes = [{h[0]['id']: Fraction(1)} for h in hulls]
    read = sum((m * h[0]['read'] for m, h in zip(masses, hulls)), Fraction())
    loss = sum((m * h[0]['loss'] for m, h in zip(masses, hulls)), Fraction())
    if read > read_cap:
        return None
    segments = []
    for j, (mass, hull) in enumerate(zip(masses, hulls)):
        if mass:
            for k, (a, b) in enumerate(zip(hull, hull[1:])):
                slope = (a['loss'] - b['loss']) / (b['read'] - a['read'])
                segments.append((-slope, j, k))
    segments.sort()
    for _, j, k in segments:
        # Slopes within a convex hull are decreasing; ties preserve order.
        assert positions[j] == k
        a, b = hulls[j][k:k + 2]
        width = masses[j] * (b['read'] - a['read'])
        fraction = min(Fraction(1), (read_cap - read) / width)
        if not fraction:
            break
        mixes[j] = {a['id']: 1 - fraction, b['id']: fraction}
        read += fraction * width
        loss += fraction * masses[j] * (b['loss'] - a['loss'])
        if fraction < 1:
            break
        positions[j] += 1
    return loss, read, [{key: val for key, val in mix.items() if val} for mix in mixes]


def _joint(args):
    views = array(args.get('views'), 'views', _MAX_VIEWS, 0)
    queries = array(args.get('queries'), 'queries', _MAX_QUERIES)
    budgets = _object(args.get('budgets'), 'budgets')
    caps = {key: nonnegative(budgets.get(key), key) for key in
            ('storage', 'construction', 'read', 'context')}
    deterministic = _boolean(args.get('deterministic', False), 'deterministic')
    view_ids, storage, construction = [], [], []
    for view in views:
        view = _object(view, 'view')
        view_ids.append(_name(view.get('id'), 'view id'))
        storage.append(nonnegative(view.get('storage'), 'view storage'))
        construction.append(nonnegative(view.get('construction'), 'view construction'))
    _unique(view_ids, 'view ids')
    index = {name: i for i, name in enumerate(view_ids)}
    parsed, masses, query_ids = [], [], []
    for query in queries:
        query = _object(query, 'query')
        query_ids.append(_name(query.get('id'), 'query id'))
        masses.append(nonnegative(query.get('mass'), 'query mass'))
        plans = []
        for plan in array(query.get('plans'), 'plans', _MAX_PLANS):
            plan = _object(plan, 'plan')
            required = array(plan.get('views'), 'plan views', _MAX_VIEWS, 0)
            if any(not isinstance(v, str) or v not in index for v in required):
                raise ValueError('plan references an unknown view')
            _unique(required, 'plan views')
            branches = [nonnegative(c, 'branch context') for c in
                        array(plan.get('branches'), 'branches', 32)]
            plans.append({'id': _name(plan.get('id'), 'plan id'),
                          'mask': sum(1 << index[v] for v in required),
                          'loss': nonnegative(plan.get('loss'), 'plan loss'),
                          'read': nonnegative(plan.get('read'), 'plan read'),
                          'context_ok': all(c <= caps['context'] for c in branches)})
        _unique([p['id'] for p in plans], 'plan ids within each query')
        parsed.append(plans)
    _unique(query_ids, 'query ids')
    if sum(masses) != 1:
        raise ValueError('query masses must sum to 1')
    best = None
    choices = 0
    for mask in range(1 << len(views)):
        spent = sum((x for i, x in enumerate(storage) if mask & (1 << i)), Fraction())
        work = sum((x for i, x in enumerate(construction) if mask & (1 << i)), Fraction())
        if spent > caps['storage'] or work > caps['construction']:
            continue
        available = [[p for p in plans if p['context_ok'] and p['mask'] & mask == p['mask']]
                     for plans in parsed]
        if any(not plans for plans in available):
            continue
        if deterministic:
            count = math.prod(map(len, available))
            choices += count
            if choices > _MAX_ENUMERATED_CHOICES:
                raise ValueError('deterministic plan enumeration exceeds 200000 choices')
            candidate = None
            best_choice = None
            for selection in product(*available):
                read = sum((m * p['read'] for m, p in zip(masses, selection)), Fraction())
                if read <= caps['read']:
                    loss = sum((m * p['loss'] for m, p in zip(masses, selection)), Fraction())
                    key = (loss, read, tuple(p['id'] for p in selection))
                    if best_choice is None or key < best_choice:
                        best_choice = key
                        candidate = (loss, read, [{p['id']: Fraction(1)} for p in selection])
        else:
            candidate = _mixed(available, masses, caps['read'])
        if candidate is None:
            continue
        loss, read, mixes = candidate
        key = (loss, read, spent, work, mask)
        if best is None or key < best[0]:
            best = (key, {'feasible': True, 'views': [v for i, v in enumerate(view_ids) if mask & (1 << i)],
                          'storage': spent, 'construction': work, 'expected_read': read,
                          'expected_loss': loss,
                          'queries': [{'id': q, 'plans': [{'id': p, 'probability': prob}
                                      for p, prob in mix.items()]}
                                     for q, mix in zip(query_ids, mixes)]})
    return json_numbers(best[1]) if best else {'feasible': False}


def _allocation(args):
    components = array(args.get('components'), 'components', 128)
    coefficients = []
    for component in components:
        component = _object(component, 'component')
        coefficients.append(nonnegative(component.get('weight'), 'weight') *
                            nonnegative(component.get('amplitude'), 'amplitude'))
    integral = _boolean(args.get('integer', False), 'integer')
    if integral:
        budget = integer(args.get('budget'), 'budget', maximum=4096)
        rates = [0] * len(coefficients)
        heap = [(-c, i) for i, c in enumerate(coefficients) if c]
        heapq.heapify(heap)
        for _ in range(budget if heap else 0):
            neg_gain, i = heapq.heappop(heap)
            rates[i] += 1
            heapq.heappush(heap, (neg_gain / 2, i))
        loss = sum((c / (2 ** r) for c, r in zip(coefficients, rates)), Fraction())
        return json_numbers({'rates': rates, 'error_bound': loss, 'integer': True})
    budget = nonnegative(args.get('budget'), 'budget')
    if budget > 100_000:
        raise ValueError('continuous budget exceeds 100000')
    # Bounded float conversion is explicit: this mode is numerical, not rational.
    logs = []
    for c in coefficients:
        if c and not Fraction(1, 10 ** 200) <= c <= 10 ** 200:
            raise ValueError('positive continuous coefficients must be in [1e-200, 1e200]')
        logs.append(math.log2(float(c)) if c else None)
    active = sorted((x for x in logs if x is not None), reverse=True)
    if not active:
        return {'rates': [0.0] * len(coefficients), 'error_bound': 0.0, 'integer': False}
    b = float(budget)
    total = 0.0
    level = active[0]
    for i, x in enumerate(active):
        total += x
        level = (total - b) / (i + 1)
        if i + 1 == len(active) or level >= active[i + 1]:
            break
    rates = [max(0.0, x - level) if x is not None else 0.0 for x in logs]
    error = sum(2.0 ** (x - r) for x, r in zip(logs, rates) if x is not None)
    return {'rates': rates, 'error_bound': error, 'integer': False}


def run(op, args):
    """Run ``joint_plans`` or ``rate_allocation`` with JSON-compatible arguments."""
    _object(args, 'args')
    if op == 'joint_plans':
        return _joint(args)
    if op == 'rate_allocation':
        return _allocation(args)
    raise ValueError('op must be joint_plans or rate_allocation')
