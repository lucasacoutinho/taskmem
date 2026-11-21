import itertools
import random
import unittest
from fractions import Fraction

from taskmem import planning


def independent_joint(args):
    """Enumerate LP vertices: all deterministic except at most one mixed query."""
    views, queries, caps = args['views'], args['queries'], args['budgets']
    best = None
    for bits in itertools.product((0, 1), repeat=len(views)):
        chosen = {v['id'] for v, bit in zip(views, bits) if bit}
        if (sum(v['storage'] * bit for v, bit in zip(views, bits)) > caps['storage'] or
                sum(v['construction'] * bit for v, bit in zip(views, bits)) > caps['construction']):
            continue
        options = [[p for p in q['plans'] if set(p['views']) <= chosen and
                    max(p['branches']) <= caps['context']] for q in queries]
        if any(not x for x in options):
            continue
        for picks in itertools.product(*options):
            read = sum(Fraction(q['mass']) * p['read'] for q, p in zip(queries, picks))
            loss = sum(Fraction(q['mass']) * p['loss'] for q, p in zip(queries, picks))
            if read <= caps['read']:
                best = loss if best is None else min(best, loss)
            if args.get('deterministic'):
                continue
            for j, (q, p) in enumerate(zip(queries, picks)):
                for replacement in options[j]:
                    dr = Fraction(q['mass']) * (replacement['read'] - p['read'])
                    if not dr:
                        continue
                    alpha = (caps['read'] - read) / dr
                    if 0 <= alpha <= 1:
                        candidate = loss + alpha * Fraction(q['mass']) * (replacement['loss'] - p['loss'])
                        best = candidate if best is None else min(best, candidate)
    return best


def plan(name, views, loss, read, *branches):
    return {'id': name, 'views': views, 'loss': loss, 'read': read, 'branches': list(branches or (1,))}


class JointTests(unittest.TestCase):
    def test_fractional_beats_deterministic(self):
        args = {'views': [], 'queries': [{'id': 'q', 'mass': 1, 'plans': [
            plan('fallback', [], 10, 0), plan('full', [], 0, 10)]}],
            'budgets': {'storage': 0, 'construction': 0, 'context': 1, 'read': 5}}
        mixed = planning.run('joint_plans', args)
        self.assertEqual((mixed['expected_loss'], mixed['expected_read']), ('5', '5'))
        self.assertEqual(mixed['queries'][0]['plans'], [
            {'id': 'fallback', 'probability': '1/2'}, {'id': 'full', 'probability': '1/2'}])
        self.assertEqual(planning.run('joint_plans', {**args, 'deterministic': True})['expected_loss'], '10')

    def test_shared_costs_context_and_infeasible(self):
        args = {'views': [{'id': 'v', 'storage': 2, 'construction': 3}],
                'queries': [{'id': q, 'mass': '1/2', 'plans': [
                    plan('fallback', [], 8, 0), plan('share', ['v'], 1, 1),
                    plan('bad_branch', [], 0, 0, 0, 2)]} for q in ('a', 'b')],
                'budgets': {'storage': 2, 'construction': 3, 'read': 1, 'context': 1}}
        result = planning.run('joint_plans', args)
        self.assertEqual((result['views'], result['storage'], result['construction'], result['expected_loss']),
                         (['v'], '2', '3', '1'))
        args['queries'][0]['plans'] = [plan('blocked', ['v'], 0, 0, 2)]
        self.assertEqual(planning.run('joint_plans', args), {'feasible': False})

    def test_small_random_catalogues_against_vertex_enumeration(self):
        rng = random.Random(831)
        for _ in range(80):
            views = [{'id': f'v{i}', 'storage': rng.randrange(3), 'construction': rng.randrange(3)} for i in range(2)]
            queries = []
            for j in range(2):
                plans = [plan('fallback', [], rng.randrange(8), rng.randrange(4))]
                for k in range(3):
                    plans.append(plan(f'p{k}', [v['id'] for v in views if rng.randrange(2)],
                                      rng.randrange(8), rng.randrange(5), rng.randrange(3), rng.randrange(3)))
                queries.append({'id': str(j), 'mass': '1/2', 'plans': plans})
            args = {'views': views, 'queries': queries,
                    'budgets': {'storage': rng.randrange(5), 'construction': rng.randrange(5),
                                'read': rng.randrange(5), 'context': 1}}
            for deterministic in (False, True):
                args['deterministic'] = deterministic
                expected = independent_joint(args)
                result = planning.run('joint_plans', args)
                self.assertEqual(result['feasible'], expected is not None)
                if expected is not None:
                    self.assertEqual(Fraction(result['expected_loss']), expected)
                    selected = set(result['views'])
                    actual_loss = actual_read = Fraction()
                    for query, distribution in zip(queries, result['queries']):
                        catalogue = {p['id']: p for p in query['plans']}
                        self.assertEqual(sum(Fraction(p['probability']) for p in distribution['plans']), 1)
                        for choice in distribution['plans']:
                            item = catalogue[choice['id']]
                            probability = Fraction(choice['probability'])
                            self.assertTrue(set(item['views']) <= selected)
                            self.assertLessEqual(max(item['branches']), args['budgets']['context'])
                            actual_loss += Fraction(query['mass']) * probability * item['loss']
                            actual_read += Fraction(query['mass']) * probability * item['read']
                    self.assertEqual(actual_loss, expected)
                    self.assertEqual(actual_read, Fraction(result['expected_read']))
                    self.assertLessEqual(actual_read, args['budgets']['read'])

    def test_enumeration_limit(self):
        queries = [{'id': str(j), 'mass': '1/6', 'plans': [plan(str(k), [], k, k)
                    for k in range(8)]} for j in range(6)]
        args = {'views': [], 'queries': queries, 'deterministic': True,
                'budgets': {'storage': 0, 'construction': 0, 'read': 10, 'context': 1}}
        with self.assertRaisesRegex(ValueError, 'enumeration exceeds'):
            planning.run('joint_plans', args)

    def test_validation(self):
        with self.assertRaises(ValueError):
            planning.run('joint_plans', {'views': [], 'queries': [], 'budgets': {}})
        with self.assertRaises(ValueError):
            planning.run('unknown', {})


class AllocationTests(unittest.TestCase):
    def test_integer_matches_exhaustive_compositions(self):
        for weights in itertools.product(range(4), repeat=3):
            for budget in range(6):
                args = {'components': [{'weight': w, 'amplitude': 1} for w in weights],
                        'budget': budget, 'integer': True}
                result = planning.run('rate_allocation', args)
                expected = min(sum(Fraction(w, 2 ** r) for w, r in zip(weights, rates))
                               for rates in itertools.product(range(budget + 1), repeat=3)
                               if sum(rates) <= budget)
                self.assertEqual(Fraction(result['error_bound']), expected)
                self.assertLessEqual(sum(result['rates']), budget)

    def test_continuous_waterfilling_and_zeros(self):
        args = {'components': [{'weight': 4, 'amplitude': 1}, {'weight': 1, 'amplitude': 1},
                               {'weight': 0, 'amplitude': 9}], 'budget': 4}
        result = planning.run('rate_allocation', args)
        self.assertEqual(result['rates'], [3.0, 1.0, 0.0])
        self.assertAlmostEqual(result['error_bound'], 1.0)
        self.assertEqual(planning.run('rate_allocation', {**args, 'budget': 0})['rates'], [0.0, 0.0, 0.0])
        zero = planning.run('rate_allocation', {'components': [{'weight': 0, 'amplitude': 1}], 'budget': 4})
        self.assertEqual(zero['rates'], [0.0])

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            planning.run('rate_allocation', {'components': [{'weight': -1, 'amplitude': 1}], 'budget': 2})
        with self.assertRaises(ValueError):
            planning.run('rate_allocation', {'components': [{'weight': 1, 'amplitude': 1}], 'budget': 4097, 'integer': True})


if __name__ == '__main__':
    unittest.main()
