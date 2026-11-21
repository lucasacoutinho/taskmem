"""Numerical examples and independent finite-search checks for risk analytics."""
from fractions import Fraction
from itertools import product
import math
import unittest

from taskmem.risk import run


class RiskTests(unittest.TestCase):
    def test_quantization_and_task_pseudometric(self):
        result = run("quantize", {"losses": [[0, "1/2", 1], [0, "1/2", 0]],
                                  "representative_losses": [[0, 1], [0, 0]],
                                  "weights": ["1/4", "1/2", "1/4"], "k": 1})
        self.assertEqual(result["representatives"], [0])
        self.assertEqual(result["distortion"], "3/8")
        self.assertEqual(result["task_distances"], [["0", "1"], ["1/2", "1/2"], ["1", "0"]])
        self.assertAlmostEqual(result["risk_error_bound_approx"], math.sqrt(3/8))

    def test_drift_concentration_precision_and_robust_choice(self):
        result = run("select", {"losses": [[0, 1], ["1/2", "1/2"]],
               "weights": ["1/4", "3/4"], "representative_losses": [[0, 1], ["1/2", "1/2"]],
               "assignments": [0, 0], "delta": "1/10", "observation_ages": [1, 0],
               "drift": "1/10", "encoded_masses": ["3/4", "1/4"], "location_error": "1/10",
               "distribution_set": [[1, 0], [0, 1]]})
        self.assertEqual(result["choice"], 0)
        self.assertEqual(result["robust_choice"], 1)
        self.assertEqual(result["n_eff"], "8/5")
        self.assertEqual(result["current_mean_age"], "1/4")
        self.assertEqual(result["next_mean_age"], "5/4")
        self.assertEqual(result["distortion"], "3/4")
        self.assertEqual(result["precision_error_bound"], "7/20")
        expected = 2 * (1/8 + 7/20 + math.sqrt(math.log(40)*5/16) + math.sqrt(3/4))
        self.assertAlmostEqual(result["excess_risk_bound_approx"], expected)

    def test_encoded_choice_and_outward_rational_bounds(self):
        from decimal import Decimal, localcontext
        from taskmem.risk import _log_upper, _root_upper
        for d in (1, 7, 1000000, 10**29):
            for n in (0, 1, 25, d, 3*d+1):
                x = Fraction(n, d)
                top = _root_upper(x)
                self.assertGreaterEqual(top**2, x)
                if top:
                    self.assertLess((top - Fraction(1, 1<<40))**2, x)
                if x >= 1:
                    with localcontext() as ctx:
                        ctx.prec = 64
                        bound = _log_upper(x)
                        self.assertGreaterEqual(Decimal(bound.numerator)/bound.denominator, (Decimal(n)/d).ln())
        args = {"weights":[1,0], "losses":[[0,1],[1,0]], "encoded_masses":[0,1],
                "delta":"1/20", "drift":0, "observation_ages":[1,0]}
        result = run("select", args)
        self.assertEqual(result["choice"], 1)
        self.assertGreaterEqual(float(Fraction(result["excess_risk_bound_upper"])), result["excess_risk_bound_approx"])
        with self.assertRaisesRegex(ValueError, "understates"):
            run("select", {**args, "encoded_losses":[[1,1],[1,0]], "location_error":"1/10"})

    def test_exact_allocation_matches_exhaustive_and_charges_controller(self):
        args = {"total_bits": 5, "demand_bits": 1, "controller_bits": 1,
                "streams": [{"rho": "1/2", "age_weights": ["1/2", "1/4"]},
                            {"rho": "1/2", "age_weights": ["1/4"]}]}
        result = run("allocation", args)
        def score(a, b):
            return sum((w * Fraction(1, 2)**(2*max(s-j, 0)) / 4
                        for s, weights in [(a, [Fraction(1, 2), Fraction(1, 4)]),
                                           (b, [Fraction(1, 4)])]
                        for j, w in enumerate(weights)), Fraction())
        expected = min((score(a,b), a+b, (a,b)) for a,b in product(range(4), repeat=2) if a+b <= 3)
        self.assertEqual(Fraction(result["surrogate_risk"]), expected[0])
        self.assertEqual(result["allocation"], list(expected[2]))
        self.assertEqual(result["history_bits"], expected[1])

    def test_appendix_counterexample_moments_and_aggregate(self):
        # The y coordinates are common within each merged/split group, so any
        # two exact values give the same x-query errors and distortion changes.
        points = [["-1/2", 1], ["1/2", 1], ["-1/20", -1], ["1/20", -1]]
        weights = [1, 1, 50, 50]
        before = run("moments", {"points": points, "weights": weights, "groups": [0,0,1,2], "smoothness": 2})
        after = run("moments", {"points": points, "weights": weights, "groups": [0,1,2,2]})
        self.assertEqual(before["distortion"], "1/204")
        self.assertEqual(after["distortion"], "1/408")
        self.assertEqual(before["smooth_bound"], "1/204")
        self.assertEqual(before["merge_costs"][-1]["cost"], "1/4")
        def query_error(result):
            estimate = sum(Fraction(g["mass"]) * abs(Fraction(g["center"][0])) for g in result["groups"]) / 102
            return abs(Fraction(6,102) - estimate)
        self.assertEqual(query_error(before), Fraction(1,102))
        self.assertEqual(query_error(after), Fraction(5,102))

    def test_current_aggregate_bound_and_invalid_inputs(self):
        r = run("drifting_aggregate", {"weights": ["1/4", "3/4"], "observation_ages": [1,0],
                                       "drift": "1/10", "variance_bound": "1/4"})
        self.assertEqual(r["current_mean_age"], "1/4")
        self.assertEqual(r["mse_bound"], "251/1600")
        for op, args in [
            ("allocation", {"total_bits": 1, "controller_bits": 2, "streams": [{"rho": "1/2", "age_weights": [1]}]}),
            ("select", {"losses": [[0,2]], "weights": ["1/2", "1/2"]}),
            ("quantize", {"losses": [[0]], "representative_losses": [[0]], "weights": [True], "k": 1}),
            ("moments", {"points": [[0],[1]], "weights": [0,1], "groups": [0,1]}),
            ("drifting_aggregate", {"weights": [1], "observation_ages": [-1], "drift": 0, "variance_bound": 0}),
        ]:
            with self.subTest(op=op), self.assertRaises(ValueError):
                run(op, args)


if __name__ == "__main__":
    unittest.main()
