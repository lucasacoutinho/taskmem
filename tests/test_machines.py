import copy
import itertools
import json
import unittest

from taskmem import machines


ALPHABET = ['a', 'b']


def machine(initial, transitions, outputs=None):
    return {'initial': initial, 'transitions': transitions,
            'outputs': list(range(len(transitions))) if outputs is None else outputs}


def direct(m, history):
    state = m['initial']
    for event in history:
        state = m['transitions'][state][ALPHABET.index(event)]
    return state


class MachineTests(unittest.TestCase):
    def test_present_online_and_compositional_classes(self):
        m = machine(0, [[1, 0], [1, 2], [2, 2]], [False, False, True])
        args = {'alphabet': ALPHABET, 'machine': m}
        present = machines.run('present', args)
        online = machines.run('quotient', args)
        monoid = machines.run('monoid', args)
        self.assertEqual(present['classes'], [[0, 1], [2]])
        self.assertEqual(online['classes'], [[0], [1], [2]])
        effects, product = monoid['effects'], monoid['product']
        self.assertGreater(len(effects), len(online['classes']))
        for i, witness in enumerate(monoid['witnesses']):
            self.assertEqual(machines.run('effect', {**args, 'events': witness})['mapping'], effects[i])
            self.assertEqual(monoid['outputs'][i], m['outputs'][direct(m, witness)])
            self.assertEqual(product[0][i], i)
            self.assertEqual(product[i][0], i)
            for j in range(len(effects)):
                self.assertEqual(effects[product[i][j]], [effects[j][s] for s in effects[i]])
                for k in range(len(effects)):
                    self.assertEqual(product[product[i][j]][k], product[i][product[j][k]])

    def test_cover_synthesis_requires_overlap_and_verification_checks_closure(self):
        world = machine(0, [[0, 2], [2, 2], [0, 1]], [0, 0, 0])
        common = {'alphabet': ALPHABET, 'world': world, 'answers': [[0, 1, 2]],
                  'acceptable': [[[2]], [[1]], [[1, 2]]]}
        self.assertFalse(machines.run('cover_synthesize', {**common, 'max_cells': 1})['feasible'])
        result = machines.run('cover_synthesize', {**common, 'max_cells': 2})
        self.assertTrue(result['feasible'])
        self.assertEqual(result['bits'], 1)
        self.assertEqual(result['cover']['cells'], [[0, 2], [1, 2]])
        self.assertTrue(machines.run('cover_verify', {**common, 'cover': result['cover']})['valid'])
        # Check independently that no two-cell partition has valid transitions.
        for mask in range(1, 7):
            cells = [[i for i in range(3) if mask & (1 << i)],
                     [i for i in range(3) if not mask & (1 << i)]]
            for initial in range(2):
                for choices in itertools.product(range(2), repeat=4):
                    cover = {'initial': initial, 'cells': cells,
                             'transitions': [list(choices[:2]), list(choices[2:])]}
                    self.assertFalse(machines.run('cover_verify', {**common, 'cover': cover})['valid'])
        bad = copy.deepcopy(result['cover'])
        bad['transitions'][0][1] = 0
        report = machines.run('cover_verify', {**common, 'cover': bad})
        self.assertIn({'kind': 'transition', 'cell': 0, 'state': 2, 'event': 'b'}, report['failures'])
        bad = {'initial': 0, 'cells': [[0, 1, 2]], 'transitions': [[0, 0]]}
        self.assertIn({'kind': 'answer', 'cell': 0}, machines.run('cover_verify', {**common, 'cover': bad})['failures'])

    def test_cover_empty_cell_and_unreachable_cell_obligations(self):
        common = {'alphabet': ALPHABET, 'world': machine(0, [[0, 0], [1, 1]]),
                  'answers': [['x']], 'acceptable': [[[0]], [[]]]}
        cover = {'initial': 0, 'cells': [[0], []], 'transitions': [[0, 0], [1, 1]]}
        self.assertEqual(machines.run('cover_verify', {**common, 'cover': cover})['centers'], [[0], [0]])
        cover['cells'][1] = [1]
        self.assertIn({'kind': 'answer', 'cell': 1},
                      machines.run('cover_verify', {**common, 'cover': cover})['failures'])

    def test_static_migration_is_sample_scoped_and_type_sensitive(self):
        samples = [[0, 'x'], [0, 'y'], [1, 'z'], [0, 'x'], [True, 'x']]
        result = machines.run('static_migration', {'samples': samples})
        self.assertEqual(result['bits'], 1)
        self.assertEqual(result['codes'], [0, 1, 0, 0, 0])
        self.assertEqual(result['fibers'], [{'old': 0, 'values': ['x', 'y']},
                                             {'old': 1, 'values': ['z']},
                                             {'old': True, 'values': ['x']}])
        self.assertEqual(machines.run('static_migration', {'samples': []})['bits'], 0)

    def test_exhaustive_limits_are_not_infeasibility(self):
        world = machine(0, [[0, 0]] * 5)
        common = {'alphabet': ALPHABET, 'world': world, 'answers': [[0]],
                  'acceptable': [[[0]]] * 5, 'max_cells': 1}
        with self.assertRaisesRegex(ValueError, 'unsupported'):
            machines.run('cover_synthesize', common)
        full = machine(0, [[1, 1, 1], [2, 0, 1], [3, 2, 2], [4, 3, 3], [0, 4, 4]])
        with self.assertRaisesRegex(ValueError, 'unsupported.*256'):
            machines.run('monoid', {'alphabet': ['a', 'b', 'c'], 'machine': full})

    def test_future_quotient_refines_current_outputs_and_discards_unreachable(self):
        # States 0 and 1 have the same output, but 'a' distinguishes them.
        m = machine(0, [[1, 0], [2, 0], [2, 2], [3, 3]], [0, 0, 1, 9])
        q = machines.run('quotient', {'alphabet': ALPHABET, 'machine': m})
        self.assertEqual(q['classes'], [[0], [1], [2]])
        self.assertEqual(q['bits'], 2)
        for n in range(5):
            for history in itertools.product(ALPHABET, repeat=n):
                state = q['initial']
                for event in history:
                    state = q['transitions'][state][ALPHABET.index(event)]
                self.assertEqual(q['outputs'][state], m['outputs'][direct(m, history)])

    def test_effects_compose_in_processing_order_and_separate_contexts(self):
        m = machine(0, [[1, 0], [1, 2], [2, 2]], [False, False, True])
        def effect(events):
            return machines.run('effect', {'alphabet': ALPHABET, 'machine': m, 'events': events})
        a, ba = effect(['a']), effect(['b', 'a'])
        self.assertNotEqual(a, ba)
        self.assertEqual(machines.run('compose', {'left': a, 'right': effect(['b'])}), effect(['a', 'b']))
        self.assertEqual(machines.run('compose', {'left': effect([]), 'right': ba}), ba)
        self.assertNotEqual(effect(['a', 'b']), effect(['b', 'a']))
        other = copy.deepcopy(a)
        other['basis'] = '0' * 64
        with self.assertRaises(ValueError):
            machines.run('compose', {'left': a, 'right': other})

    def test_correlated_family_fibers_and_online_exactness(self):
        old = machine(0, [[0, 0]])
        # Three reachable states, plus a fourth unreachable state.
        candidate = machine(0, [[1, 2], [1, 2], [1, 2], [3, 3]])
        args = {'alphabet': ALPHABET, 'old': old, 'candidates': [candidate, candidate]}
        plan = machines.run('plan', args)
        self.assertEqual(plan['bits'], 2)
        self.assertEqual(plan['reachable_count'], 3)
        self.assertEqual(plan['fibers'], [{'old': 0, 'vectors': [[0, 0], [1, 1], [2, 2]]}])
        # Three states require at least two binary bits; independent candidate
        # products would incorrectly count nine reachable vectors.
        self.assertGreater(len(plan['fibers'][0]['vectors']), 2 ** (plan['bits'] - 1))
        self.assertLessEqual(len(plan['fibers'][0]['vectors']), 2 ** plan['bits'])
        state = machines.run('start', {'plan': plan})
        self.assertEqual(state, {'old': 0, 'aux': 0})
        for event in ['a', 'b', 'b', 'a']:
            state = machines.run('step', {'plan': plan, 'state': state, 'event': event})
            expected = 1 if event == 'a' else 2
            for i in range(2):
                self.assertEqual(machines.run('decode', {'plan': plan, 'state': state, 'candidate': i}),
                                 {'state': expected, 'output': expected})
        self.assertEqual(json.loads(json.dumps(plan)), plan)
        self.assertEqual(machines.run('plan', args), plan)

    def test_varying_fibers_code_can_be_reused(self):
        old = machine(0, [[1, 0], [1, 0]])
        candidate = machine(0, [[1, 0], [1, 0], [2, 2]])
        plan = machines.run('plan', {'alphabet': ALPHABET, 'old': old, 'candidates': [candidate]})
        self.assertEqual(plan['bits'], 0)
        self.assertEqual(plan['reachable_count'], 2)
        for history in [[], ['a'], ['b'], ['a', 'b'], ['b', 'a']]:
            state = machines.run('start', {'plan': plan})
            for event in history:
                state = machines.run('step', {'plan': plan, 'state': state, 'event': event})
            self.assertEqual(state['aux'], 0)
            self.assertEqual(state['old'], direct(old, history))
            self.assertEqual(machines.run('decode', {'plan': plan, 'state': state, 'candidate': 0})['state'],
                             direct(candidate, history))

    def test_every_reachable_product_state_and_transition(self):
        old = machine(0, [[1, 0], [0, 1]])
        candidate = machine(0, [[1, 2], [1, 2], [1, 2]])
        plan = machines.run('plan', {'alphabet': ALPHABET, 'old': old, 'candidates': [candidate]})
        self.assertEqual(plan['bits'], 2)
        reached = set()
        for n in range(7):
            for history in itertools.product(ALPHABET, repeat=n):
                state = machines.run('start', {'plan': plan})
                for event in history:
                    state = machines.run('step', {'plan': plan, 'state': state, 'event': event})
                expected = (direct(old, history), direct(candidate, history))
                reached.add(expected)
                self.assertEqual(state['old'], expected[0])
                decoded = machines.run('decode', {'plan': plan, 'state': state, 'candidate': 0})
                self.assertEqual(decoded['state'], expected[1])
                for event in ALPHABET:
                    next_state = machines.run('step', {'plan': plan, 'state': state, 'event': event})
                    next_decoded = machines.run('decode', {'plan': plan, 'state': next_state, 'candidate': 0})
                    self.assertEqual((next_state['old'], next_decoded['state']),
                                     (direct(old, history + (event,)), direct(candidate, history + (event,))))
        listed = {(f['old'], vector[0]) for f in plan['fibers'] for vector in f['vectors']}
        self.assertEqual(reached, listed)
        self.assertEqual(max(len(f['vectors']) for f in plan['fibers']), 3)

    def test_observable_window_three_reachable_blocks(self):
        w = machines.run('window', {'alphabet': ['0', '1'], 'initial': 0,
                                    'edges': [[True, True], [False, True]], 'depth': 1})
        self.assertEqual(w['outputs'], [['0', '0'], ['1', '0'], ['1', '1']])
        self.assertEqual(w['transitions'][2][0], 2)  # disabled input is a no-op
        self.assertEqual(len(w['outputs']), 3)

    def test_invalid_and_tampered_inputs(self):
        old = machine(0, [[0, 0]])
        plan = machines.run('plan', {'alphabet': ALPHABET, 'old': old, 'candidates': [old]})
        bad = copy.deepcopy(plan)
        bad['bits'] = True
        for op, args in [
            ('start', {'plan': bad}),
            ('step', {'plan': plan, 'state': {'old': 0, 'aux': True}, 'event': 'a'}),
            ('step', {'plan': plan, 'state': {'old': 0, 'aux': 0}, 'event': 'z'}),
            ('decode', {'plan': plan, 'state': {'old': 0, 'aux': 1}, 'candidate': 0}),
            ('decode', {'plan': plan, 'state': {'old': 0, 'aux': 0}, 'candidate': -1}),
            ('plan', {'alphabet': ['a', 'a'], 'old': old, 'candidates': [old]}),
            ('quotient', {'alphabet': ALPHABET, 'machine': machine(0, [[False, 0]])}),
            ('quotient', {'alphabet': ALPHABET, 'machine': machine(0, [[0, 0]], [float('nan')])}),
            ('window', {'alphabet': ALPHABET, 'initial': 0, 'edges': [[False, True], [True, True]], 'depth': 1}),
            ('start', {'plan': plan, 'extra': 0}),
        ]:
            with self.subTest(op=op, args=args), self.assertRaises(ValueError):
                machines.run(op, args)

    def test_declared_product_limit_before_enumeration(self):
        m = machine(0, [[0, 0] for _ in range(101)])
        with self.assertRaisesRegex(ValueError, 'declared product'):
            machines.run('plan', {'alphabet': ALPHABET, 'old': m, 'candidates': [m, m]})


if __name__ == '__main__':
    unittest.main()
