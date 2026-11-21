from fractions import Fraction
from math import gcd
import unittest
from unittest.mock import patch

from taskmem import temporal


def q(value):
    return Fraction(value)


class TemporalTests(unittest.TestCase):
    def test_realizations_match_direct_convolution(self):
        cases = [
            ({'kind': 'window', 'width': 0}, lambda j: 0, 0),
            ({'kind': 'window', 'width': 3}, lambda j: int(j < 3), 3),
            ({'kind': 'recurrence', 'initial': [0, 0, 1], 'coefficients': [0, 0, 0]},
             lambda j: int(j == 2), 3),
            ({'kind': 'recurrence', 'initial': [1, 1, 1], 'coefficients': [0, 0, 1]},
             lambda j: 1, 1),
            ({'kind': 'recurrence', 'initial': [], 'coefficients': []}, lambda j: 0, 0),
            ({'kind': 'exponential', 'rates': ['1/2', '1/3', '1/2'], 'gains': [2, 3, -1]},
             lambda j: Fraction(1, 2)**j + 3 * Fraction(1, 3)**j, 2),
        ]
        inputs = [Fraction(2), Fraction(-1), Fraction(3, 2), Fraction(0), Fraction(4), Fraction(-3)]
        for args, kernel, dimension in cases:
            with self.subTest(args=args):
                with patch.object(temporal, '_reduce', wraps=temporal._reduce) as reduce:
                    plan = temporal.run('realize', args)
                self.assertEqual(reduce.call_count, 2)
                self.assertEqual(plan['dimension'], dimension)
                state = plan['state']
                for t, value in enumerate(inputs):
                    step = temporal.run('step', {**plan, 'state': state, 'input': str(value)})
                    state = step['state']
                    expected = sum((kernel(t - i) * u for i, u in enumerate(inputs[:t+1])), Fraction())
                    self.assertEqual(q(step['output']), expected)

    def test_hankel_rank_and_inverse_age_bound(self):
        for size in range(1, 7):
            samples = [str(Fraction(1, i + 1)) for i in range(2 * size - 1)]
            result = temporal.run('hankel', {'samples': samples, 'size': size})
            self.assertEqual(result['section_rank'], size)
            self.assertFalse(result['infinite_rank_determined'])
        self.assertEqual(temporal.run('realize', {'kind': 'inverse_age'})['dimension'], 'infinite')
        approx = temporal.run('inverse_approx', {'horizon': 12, 'modes': 4, 'input_bound': '3/2'})
        rates, gains = list(map(q, approx['rates'])), list(map(q, approx['gains']))
        errors = [Fraction(1, j+1) - sum((g*r**j for g, r in zip(gains, rates)), Fraction())
                  for j in range(12)]
        bound = q(approx['uniform_output_error'])
        self.assertEqual(bound, Fraction(3, 2) * sum(map(abs, errors), Fraction()))
        inputs = [Fraction(3, 2) * (1 if e >= 0 else -1) for e in reversed(errors)]
        self.assertEqual(abs(sum((e*u for e, u in zip(errors, reversed(inputs))), Fraction())), bound)

    def test_affine_markov_and_error_composition(self):
        affine = temporal.run('affine', {'first_matrix': [[1, 2], [0, 1]], 'first_offset': [1, 2],
                                          'second_matrix': [[2, 0], [1, 1]], 'second_offset': [-1, 3]})
        self.assertEqual(affine, {'matrix': [['2', '4'], ['1', '3']], 'offset': ['1', '6']})
        composed = temporal.run('markov', {'first': [['1/2', '1/2'], [1, 0]],
            'second': [['3/4', '1/4'], ['1/4', '3/4']],
            'first_approx': [['3/4', '1/4'], ['3/4', '1/4']],
            'second_approx': [['1', '0'], ['1/4', '3/4']]})
        self.assertEqual(composed['composed'], [['1/2', '1/2'], ['3/4', '1/4']])
        self.assertEqual(q(composed['contraction']), Fraction(1, 2))
        self.assertLessEqual(q(composed['observed_error']), q(composed['error_bound']))
        error = temporal.run('chunk_error', {'first_error': '1/5', 'second_error': '1/7',
                                              'second_lipschitz': '1/2', 'recompression': '1/11'})
        self.assertEqual(q(error['uniform_error_bound']), Fraction(1, 10) + Fraction(1, 7) + Fraction(1, 11))

    def test_returned_state_can_be_used_on_the_next_event(self):
        model = temporal.run("realize", {"kind": "sum"})
        value = (1 << 256) - 1
        for n in range(1, 6):
            out = temporal.run("step", {**model, "input": value})
            model["state"] = out["state"]
            self.assertEqual(Fraction(out["output"]), n * value)
        model["state"] = [str(Fraction(1 << 1024, 3))]
        self.assertEqual(Fraction(temporal.run("step", {**model, "input": 0})["output"]), Fraction(1 << 1024, 3))

    def test_rational_growth_and_input_limits_are_rejected(self):
        with self.assertRaisesRegex(ValueError, 'rational bit limit'):
            temporal.run('step', {'initial': [1], 'coefficients': [0], 'state': [0], 'input': 1 << 256})
        denominators = []
        candidate = 1 << 150
        while len(denominators) < 32:
            candidate += 1
            if all(gcd(candidate, old) == 1 for old in denominators):
                denominators.append(candidate)
        with self.assertRaisesRegex(ValueError, 'exact arithmetic exceeds'):
            temporal.run('realize', {'kind': 'recurrence', 'initial': [1] * 32,
                'coefficients': [f'1/{d}' for d in denominators]})
        with patch.object(temporal, 'MAX_WORK', 1):
            with self.assertRaisesRegex(ValueError, 'work limit'):
                temporal.run('realize', {'kind': 'sum'})
        self.assertEqual(temporal.run('realize', {'kind': 'sum'})['dimension'], 1)


if __name__ == '__main__':
    unittest.main()
