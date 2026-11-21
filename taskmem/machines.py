"""Finite deterministic memory constructions for explicit, total machines.

``run`` accepts JSON-compatible arguments and returns JSON-compatible results.
States and transition entries are zero-based integers; transition columns follow
``alphabet``. Outputs are arbitrary finite JSON values. Tables are public model
and codebook resources; the reported bits count persistent state only.

Operations: ``present`` groups reachable states by current output; ``quotient``
builds the reachable minimal future-output machine; ``monoid`` enumerates its
transition effects and multiplication table;
``effect`` and ``compose`` summarize chunks on that quotient; ``plan`` builds a
joint reachable migration codebook; ``start``, ``step``, and ``decode`` use it.
``window`` builds the reachable padded observation-block machine for a finite
transition graph (disabled inputs leave its state unchanged).

``cover_verify`` and ``cover_synthesize`` use an explicit finite answer domain:
``answers[q]`` is a nonempty list of JSON values, and ``acceptable[x][q]``
lists indices of answers allowed at world state x for query q. A cover has
``initial``, ``transitions``, and ``cells`` (lists of world-state indices).
Synthesis searches up to ``max_cells`` and may return overlapping cells.
``static_migration`` computes codebooks for only the supplied [old, new] pairs;
it makes no claim about unsampled histories.
"""

import hashlib
import itertools
import json

MAX_STATES = 128
MAX_ALPHABET = 32
MAX_CANDIDATES = 8
MAX_PRODUCT = 1_000_000
MAX_REACHABLE = 4096
MAX_EVENTS = 100_000
MAX_OUTPUT_BYTES = 4096
MAX_DEPTH = 16
MAX_COVER_SEARCH_STATES = 4
MAX_COVER_SEARCH_CELLS = 4
MAX_MONOID_STATES = 8
MAX_MONOID_EFFECTS = 256
MAX_SAMPLES = 4096


def _object(value, keys, name):
    if not isinstance(value, dict) or set(value) != set(keys):
        raise ValueError(f"{name} must have exactly {', '.join(keys)}")
    return value


def _int(value, name, upper):
    if isinstance(value, bool) or not isinstance(value, int) or not 0 <= value < upper:
        raise ValueError(f"{name} must be an integer in [0, {upper})")
    return value


def _alphabet(value):
    if (not isinstance(value, list) or not 1 <= len(value) <= MAX_ALPHABET
            or any(not isinstance(x, str) or not x for x in value)
            or len(set(value)) != len(value)):
        raise ValueError("alphabet must be a nonempty list of unique nonempty strings, at most 32")
    return list(value)


def _json(value):
    def check(x):
        if x is None or isinstance(x, (str, bool, int)):
            return
        if isinstance(x, float):
            import math
            if math.isfinite(x):
                return
        if isinstance(x, list):
            for item in x:
                check(item)
            return
        if isinstance(x, dict) and all(isinstance(k, str) for k in x):
            for item in x.values():
                check(item)
            return
        raise ValueError("outputs must contain finite JSON values with string object keys")
    try:
        check(value)
        encoded = json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False)
    except (ValueError, TypeError, RecursionError, OverflowError) as exc:
        raise ValueError("invalid JSON output") from exc
    if len(encoded) > MAX_OUTPUT_BYTES:
        raise ValueError("output exceeds size limit")
    return encoded


def _machine(value, alphabet):
    _object(value, ('initial', 'transitions', 'outputs'), 'machine')
    rows, outputs = value['transitions'], value['outputs']
    if not isinstance(rows, list) or not 1 <= len(rows) <= MAX_STATES:
        raise ValueError("machine must have 1 to 128 states")
    n = len(rows)
    initial = _int(value['initial'], 'initial', n)
    if not isinstance(outputs, list) or len(outputs) != n:
        raise ValueError("outputs must have one value per state")
    for output in outputs:
        _json(output)
    transitions = []
    for row in rows:
        if not isinstance(row, list) or len(row) != len(alphabet):
            raise ValueError("each transition row must match the alphabet")
        transitions.append([_int(x, 'transition', n) for x in row])
    # JSON round trip makes independent output objects and normalizes dictionaries.
    return {'initial': initial, 'transitions': transitions,
            'outputs': json.loads(json.dumps(outputs, allow_nan=False))}


def _reachable(machine):
    found = [machine['initial']]
    seen = set(found)
    for state in found:
        for dest in machine['transitions'][state]:
            if dest not in seen:
                seen.add(dest)
                found.append(dest)
    return found


def _quotient(alphabet, machine):
    reachable = _reachable(machine)
    # Assign ids in BFS order on every iteration, for stable reproducibility.
    classes = {s: 0 for s in reachable}
    while True:
        ids = {}
        new = {}
        for s in reachable:
            key = (_json(machine['outputs'][s]),
                   tuple(classes[t] for t in machine['transitions'][s]))
            if key not in ids:
                ids[key] = len(ids)
            new[s] = ids[key]
        if new == classes:
            break
        classes = new
    representatives = [next(s for s in reachable if classes[s] == i)
                       for i in range(len(set(classes.values())))]
    return {'initial': classes[machine['initial']],
            'transitions': [[classes[t] for t in machine['transitions'][s]] for s in representatives],
            'outputs': [machine['outputs'][s] for s in representatives],
            'classes': [[s for s in reachable if classes[s] == i] for i in range(len(representatives))],
            'reachable': reachable,
            'bits': (len(representatives) - 1).bit_length()}


def _events(value, alphabet):
    if not isinstance(value, list) or len(value) > MAX_EVENTS:
        raise ValueError("events must be a list within the event limit")
    indices = {event: i for i, event in enumerate(alphabet)}
    result = []
    for event in value:
        if not isinstance(event, str) or event not in indices:
            raise ValueError("event is not in alphabet")
        result.append(indices[event])
    return result


def _plan(alphabet, old, candidates):
    if not isinstance(candidates, list) or not 1 <= len(candidates) <= MAX_CANDIDATES:
        raise ValueError("candidates must contain 1 to 8 machines")
    old = _machine(old, alphabet)
    candidates = [_machine(m, alphabet) for m in candidates]
    machines = [old] + candidates
    product = 1
    for m in machines:
        product *= len(m['transitions'])
        if product > MAX_PRODUCT:
            raise ValueError("declared product exceeds limit")
    initial = tuple(m['initial'] for m in machines)
    reached = [initial]
    seen = {initial}
    for state in reached:
        for event in range(len(alphabet)):
            dest = tuple(m['transitions'][s][event] for m, s in zip(machines, state))
            if dest not in seen:
                if len(reached) >= MAX_REACHABLE:
                    raise ValueError("reachable product exceeds limit")
                seen.add(dest)
                reached.append(dest)
    fibers = {}
    for state in reached:
        fibers.setdefault(state[0], []).append(list(state[1:]))
    fiber_list = [{'old': old_state, 'vectors': fibers[old_state]}
                  for old_state in sorted(fibers)]
    max_fiber = max(len(x['vectors']) for x in fiber_list)
    return {'version': 1, 'alphabet': alphabet, 'old': old, 'candidates': candidates,
            'fibers': fiber_list, 'bits': (max_fiber - 1).bit_length(),
            'reachable_count': len(reached)}


def _validated_plan(value):
    _object(value, ('version', 'alphabet', 'old', 'candidates', 'fibers', 'bits', 'reachable_count'), 'plan')
    alphabet = _alphabet(value['alphabet'])
    plan = _plan(alphabet, value['old'], value['candidates'])
    # Type-sensitive comparison prevents bool/int aliases in supplied encodings.
    if _canonical(value) != _canonical(plan):
        raise ValueError("plan does not match its machine specifications")
    return plan


def _canonical(value):
    try:
        return json.dumps(value, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False)
    except (ValueError, TypeError, RecursionError) as exc:
        raise ValueError("value is not JSON") from exc


def _state(plan, value):
    _object(value, ('old', 'aux'), 'state')
    old = _int(value['old'], 'old state', len(plan['old']['transitions']))
    fiber = next((f['vectors'] for f in plan['fibers'] if f['old'] == old), None)
    if fiber is None:
        raise ValueError("old state is unreachable")
    aux = _int(value['aux'], 'aux', len(fiber))
    return old, aux, fiber[aux]


def _encode(plan, old, vector):
    fiber = next(f['vectors'] for f in plan['fibers'] if f['old'] == old)
    return {'old': old, 'aux': fiber.index(vector)}


def _window(alphabet, initial, edges, depth):
    initial = _int(initial, 'initial', len(alphabet))
    if isinstance(depth, bool) or not isinstance(depth, int) or not 0 <= depth <= MAX_DEPTH:
        raise ValueError("depth must be an integer from 0 to 16")
    if (not isinstance(edges, list) or len(edges) != len(alphabet)
            or any(not isinstance(row, list) or len(row) != len(alphabet)
                   or any(type(x) is not bool for x in row) for row in edges)):
        raise ValueError("edges must be a square boolean matrix")
    if not edges[initial][initial]:
        raise ValueError("initial observation must have a self-loop")
    first = (initial,) * (depth + 1)
    blocks = [first]
    indexes = {first: 0}
    transitions = []
    for block in blocks:
        row = []
        for symbol in range(len(alphabet)):
            dest = (symbol,) + block[:-1] if edges[block[0]][symbol] else block
            if dest not in indexes:
                if len(blocks) >= MAX_STATES:
                    raise ValueError("window states exceed machine limit")
                indexes[dest] = len(blocks)
                blocks.append(dest)
            row.append(indexes[dest])
        transitions.append(row)
    return {'initial': 0, 'transitions': transitions,
            'outputs': [[alphabet[i] for i in b] for b in blocks]}


def _present(machine):
    groups = {}
    for state in _reachable(machine):
        groups.setdefault(_json(machine['outputs'][state]), []).append(state)
    classes = list(groups.values())
    return {'classes': classes, 'outputs': [machine['outputs'][c[0]] for c in classes],
            'bits': (len(classes) - 1).bit_length()}


def _monoid(alphabet, machine):
    q = _quotient(alphabet, machine)
    n = len(q['transitions'])
    if n > MAX_MONOID_STATES or len(alphabet) > 8:
        raise ValueError('unsupported: monoid enumeration is limited to 8 quotient states and 8 events')
    effects = [tuple(range(n))]
    witnesses = [[]]
    indexes = {effects[0]: 0}
    for effect in effects:
        for event in range(len(alphabet)):
            dest = tuple(q['transitions'][s][event] for s in effect)
            if dest not in indexes:
                if len(effects) >= MAX_MONOID_EFFECTS:
                    raise ValueError('unsupported: transition monoid exceeds 256 effects')
                indexes[dest] = len(effects)
                effects.append(dest)
                witnesses.append(witnesses[indexes[effect]] + [alphabet[event]])
    product = [[indexes[tuple(right[s] for s in left)] for right in effects]
               for left in effects]
    basis = hashlib.sha256(_canonical({'alphabet': alphabet, 'quotient': q}).encode()).hexdigest()
    return {'basis': basis, 'quotient': q, 'effects': [list(e) for e in effects],
            'witnesses': witnesses, 'product': product, 'identity': 0,
            'outputs': [q['outputs'][e[q['initial']]] for e in effects],
            'bits': (len(effects) - 1).bit_length()}


def _cover_data(alphabet, world, answers, acceptable):
    world = _machine(world, alphabet)
    if (not isinstance(answers, list) or not 1 <= len(answers) <= 16
            or any(not isinstance(row, list) or not 1 <= len(row) <= 32 for row in answers)):
        raise ValueError('answers must contain 1 to 16 nonempty domains of at most 32 values')
    for domain in answers:
        keys = [_json(value) for value in domain]
        if len(set(keys)) != len(keys):
            raise ValueError('answer values must be unique within each domain')
    if not isinstance(acceptable, list) or len(acceptable) != len(world['transitions']):
        raise ValueError('acceptable must have one entry per world state')
    allowed = []
    for state in acceptable:
        if not isinstance(state, list) or len(state) != len(answers):
            raise ValueError('acceptable must have one entry per query')
        row = []
        for choices, domain in zip(state, answers):
            if not isinstance(choices, list):
                raise ValueError('acceptable choices must be lists of answer indices')
            indices = [_int(choice, 'answer index', len(domain)) for choice in choices]
            if len(indices) != len(set(indices)):
                raise ValueError('duplicate answer index')
            row.append(set(indices))
        allowed.append(row)
    return world, allowed


def _centers(cell, answers, allowed):
    result = []
    for query, domain in enumerate(answers):
        common = set(range(len(domain)))
        for state in cell:
            common.intersection_update(allowed[state][query])
        if not common:
            return None
        result.append(min(common))
    return result


def _cover_verify(alphabet, world, answers, allowed, cover):
    _object(cover, ('initial', 'transitions', 'cells'), 'cover')
    cells, rows = cover['cells'], cover['transitions']
    if not isinstance(cells, list) or not 1 <= len(cells) <= MAX_STATES:
        raise ValueError('cover must have 1 to 128 cells')
    initial = _int(cover['initial'], 'cover initial', len(cells))
    normalized = []
    for cell in cells:
        if not isinstance(cell, list):
            raise ValueError('each cell must be a list')
        members = [_int(x, 'cell state', len(world['transitions'])) for x in cell]
        if len(set(members)) != len(members):
            raise ValueError('duplicate cell state')
        normalized.append(set(members))
    if not isinstance(rows, list) or len(rows) != len(cells):
        raise ValueError('cover transitions must have one row per cell')
    transitions = []
    for row in rows:
        if not isinstance(row, list) or len(row) != len(alphabet):
            raise ValueError('cover transition rows must match alphabet')
        transitions.append([_int(x, 'cover transition', len(cells)) for x in row])
    failures = []
    if world['initial'] not in normalized[initial]:
        failures.append({'kind': 'initial'})
    centers = []
    for i, cell in enumerate(normalized):
        center = _centers(cell, answers, allowed)
        centers.append(center)
        if center is None:
            failures.append({'kind': 'answer', 'cell': i})
        for event, dest in enumerate(transitions[i]):
            for state in sorted(cell):
                if world['transitions'][state][event] not in normalized[dest]:
                    failures.append({'kind': 'transition', 'cell': i,
                                     'state': state, 'event': alphabet[event]})
    return {'valid': not failures, 'centers': centers, 'failures': failures}


def _cover_synthesize(alphabet, world, answers, allowed, max_cells):
    n = len(world['transitions'])
    if (n > MAX_COVER_SEARCH_STATES or len(alphabet) > 8 or
            isinstance(max_cells, bool) or not isinstance(max_cells, int) or
            not 1 <= max_cells <= MAX_COVER_SEARCH_CELLS):
        raise ValueError('unsupported: synthesis is limited to 4 world states, 4 cells, and 8 events')
    # Duplicate and empty cells are unnecessary for a minimal reachable machine.
    cells = [tuple(i for i in range(n) if mask & (1 << i))
             for mask in range(1, 1 << n)]
    cells = [c for c in cells if _centers(c, answers, allowed) is not None]
    for size in range(1, max_cells + 1):
        for selected in itertools.combinations(cells, size):
            initial = next((i for i, c in enumerate(selected) if world['initial'] in c), None)
            if initial is None:
                continue
            transitions = []
            for cell in selected:
                row = []
                for event in range(len(alphabet)):
                    image = {world['transitions'][s][event] for s in cell}
                    dest = next((i for i, c in enumerate(selected) if image.issubset(c)), None)
                    if dest is None:
                        break
                    row.append(dest)
                if len(row) != len(alphabet):
                    break
                transitions.append(row)
            if len(transitions) == size:
                cover = {'initial': initial, 'transitions': transitions,
                         'cells': [list(c) for c in selected]}
                return {'feasible': True, 'cover': cover,
                        'centers': [_centers(c, answers, allowed) for c in selected],
                        'bits': (size - 1).bit_length()}
    return {'feasible': False, 'cover': None, 'centers': None, 'bits': None}


def _static_migration(samples):
    if not isinstance(samples, list) or len(samples) > MAX_SAMPLES:
        raise ValueError('samples must be a list of at most 4096 pairs')
    fibers = {}
    codes = []
    for pair in samples:
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError('each sample must be an [old, new] pair')
        old_key, new_key = (_json(v) for v in pair)
        fiber = fibers.setdefault(old_key, {'old': pair[0], 'values': [], 'indices': {}})
        if new_key not in fiber['indices']:
            fiber['indices'][new_key] = len(fiber['values'])
            fiber['values'].append(pair[1])
        codes.append(fiber['indices'][new_key])
    result = [{'old': fiber['old'], 'values': fiber['values']} for fiber in fibers.values()]
    width = max((len(f['values']) for f in result), default=0)
    return {'fibers': result, 'codes': codes, 'bits': max(0, width - 1).bit_length(),
            'sample_count': len(samples)}


def operate(plan, op, args):
    """Use an internally constructed or previously validated portfolio plan."""
    if op == 'start':
        return _encode(plan, plan['old']['initial'], [m['initial'] for m in plan['candidates']])
    old, _, vector = _state(plan, args['state'])
    if op == 'decode':
        candidate = _int(args['candidate'], 'candidate', len(vector))
        state = vector[candidate]
        return {'state': state, 'output': plan['candidates'][candidate]['outputs'][state]}
    event = _events([args['event']], plan['alphabet'])[0]
    new_old = plan['old']['transitions'][old][event]
    new_vector = [m['transitions'][s][event] for m, s in zip(plan['candidates'], vector)]
    return _encode(plan, new_old, new_vector)


def run(op, args):
    """Execute a bounded finite-machine operation; invalid inputs raise ValueError."""
    if not isinstance(op, str) or not isinstance(args, dict):
        raise ValueError("op must be a string and args an object")
    if op in ('present', 'monoid'):
        _object(args, ('alphabet', 'machine'), 'args')
        alphabet = _alphabet(args['alphabet'])
        machine = _machine(args['machine'], alphabet)
        return _present(machine) if op == 'present' else _monoid(alphabet, machine)
    if op == 'static_migration':
        _object(args, ('samples',), 'args')
        return _static_migration(args['samples'])
    if op in ('cover_verify', 'cover_synthesize'):
        keys = ('alphabet', 'world', 'answers', 'acceptable',
                'cover' if op == 'cover_verify' else 'max_cells')
        _object(args, keys, 'args')
        alphabet = _alphabet(args['alphabet'])
        world, allowed = _cover_data(alphabet, args['world'], args['answers'], args['acceptable'])
        if op == 'cover_verify':
            return _cover_verify(alphabet, world, args['answers'], allowed, args['cover'])
        return _cover_synthesize(alphabet, world, args['answers'], allowed, args['max_cells'])
    if op == 'plan':
        _object(args, ('alphabet', 'old', 'candidates'), 'args')
        return _plan(_alphabet(args['alphabet']), args['old'], args['candidates'])
    if op in ('start', 'step', 'decode'):
        keys = {'start': ('plan',), 'step': ('plan', 'state', 'event'),
                'decode': ('plan', 'state', 'candidate')}[op]
        _object(args, keys, 'args')
        plan = _validated_plan(args['plan'])
        return operate(plan, op, args)
    if op in ('quotient', 'effect'):
        _object(args, ('alphabet', 'machine') if op == 'quotient' else ('alphabet', 'machine', 'events'), 'args')
        alphabet = _alphabet(args['alphabet'])
        quotient = _quotient(alphabet, _machine(args['machine'], alphabet))
        if op == 'quotient':
            return quotient
        basis = hashlib.sha256(_canonical({'alphabet': alphabet, 'quotient': quotient}).encode()).hexdigest()
        mapping = list(range(len(quotient['transitions'])))
        for event in _events(args['events'], alphabet):
            mapping = [quotient['transitions'][s][event] for s in mapping]
        return {'basis': basis, 'mapping': mapping}
    if op == 'compose':
        _object(args, ('left', 'right'), 'args')
        left, right = args['left'], args['right']
        for effect in (left, right):
            _object(effect, ('basis', 'mapping'), 'effect')
            if (not isinstance(effect['basis'], str) or len(effect['basis']) != 64
                    or any(c not in '0123456789abcdef' for c in effect['basis'])):
                raise ValueError("invalid effect basis")
            mapping = effect['mapping']
            if not isinstance(mapping, list) or not 1 <= len(mapping) <= MAX_STATES:
                raise ValueError("invalid effect mapping")
            for state in mapping:
                _int(state, 'effect state', len(mapping))
        if left['basis'] != right['basis'] or len(left['mapping']) != len(right['mapping']):
            raise ValueError("effect bases differ")
        return {'basis': left['basis'], 'mapping': [right['mapping'][s] for s in left['mapping']]}
    if op == 'window':
        _object(args, ('alphabet', 'initial', 'edges', 'depth'), 'args')
        alphabet = _alphabet(args['alphabet'])
        return _window(alphabet, args['initial'], args['edges'], args['depth'])
    raise ValueError("unknown operation")
