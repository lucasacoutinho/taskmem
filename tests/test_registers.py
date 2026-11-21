from fractions import Fraction
from itertools import product
import json
import unittest

from taskmem import registers


def frac(value):
    return Fraction(value["numerator"], value["denominator"])


def process(bits, rho):
    values = [Fraction(0)]
    for bit in bits:
        values.append(rho * values[-1] + (1 - rho) * bit)
    return values


class RegisterTests(unittest.TestCase):
    def exercise(self, args, length):
        rho = Fraction(args["rho"])
        plan = registers.run("plan", args)
        self.assertTrue(plan["constructible"])
        for n in range(length + 1):
            for bits in product((0, 1), repeat=n):
                state = registers.run("start", args)["state"]
                for time, bit in enumerate(bits, 1):
                    state = registers.run("step", {"state": state, "event": bit, "time": time})["state"]
                    state = json.loads(json.dumps(state))
                    self.assertLess(state["payload"], 2 ** state["width"])
                values = process(bits, rho)
                for age in range(min(n, args["horizon"]) + 1):
                    actual = registers.run("query", {"state": state, "age": age, "time": n})
                    self.assertLessEqual(abs(frac(actual["value"]) - values[n-age]), frac(actual["error_bound"]))
                    self.assertLessEqual(frac(actual["error_bound"]), Fraction(args["epsilon"]))

    def test_full_exhaustive(self):
        for rho, eps, d in (("1/2", "1/8", 2), ("1/4", "1/64", 2),
                            ("3/4", "1/4", 2), ("1/4", "1/2", 3)):
            with self.subTest(rho=rho, eps=eps, horizon=d):
                self.exercise({"family": "full", "rho": rho, "epsilon": eps, "horizon": d}, 7)

    def test_sampled_exhaustive_and_packing(self):
        for family, stride, eps, horizon in (("stride", 2, "13/32", 4),
                                              ("phase", 2, "13/32", 4),
                                              ("stride", 3, "31/64", 6),
                                              ("phase", 3, "31/64", 6),
                                              ("phase", 1, "1/8", 2)):
            with self.subTest(family=family, stride=stride):
                self.exercise({"family": family, "rho": "1/4", "epsilon": eps,
                               "horizon": horizon, "stride": stride}, 7)

    def test_payload_is_the_actual_packed_suffix(self):
        for family in ("full", "stride", "phase"):
            args = {"family": family, "rho": "1/4", "epsilon": "13/32",
                    "horizon": 4, "stride": 2}
            state = registers.run("start", args)["state"]
            events = [1, 0, 1, 1, 0, 1, 0]
            for time, event in enumerate(events, 1):
                state = registers.run("step", {"state": state, "event": event, "time": time})["state"]
                if family == "full":
                    relevant = events[:time][-state["width"]:]
                    expected = sum(bit << i for i, bit in enumerate(reversed(relevant)))
                else:
                    relevant = events[1:time:2][-3:]
                    expected = sum(bit << i for i, bit in enumerate(reversed(relevant)))
                    if family == "phase":
                        expected = (expected << 1) | (time % 2)
                self.assertEqual(state["payload"], expected)

    def test_capacity_thresholds(self):
        fine = {"family": "full", "rho": "1/2", "epsilon": "1/8", "horizon": 3}
        self.assertEqual(registers.run("plan", fine)["minimum_bits"], 5)
        fine.update(rho="1/4", epsilon="1/40")
        self.assertEqual(registers.run("plan", fine)["minimum_bits"], 6)
        fine.update(epsilon="3/8")
        self.assertIsNone(registers.run("plan", fine)["minimum_bits"])
        fine.update(epsilon="1/2")
        self.assertEqual(registers.run("plan", fine)["minimum_bits"], 0)
        fine.update(epsilon="0")
        self.assertTrue(registers.run("plan", fine)["no_finite_memory_proved"])
        with self.assertRaises(ValueError):
            registers.run("start", fine)
        coarse = {"family": "stride", "rho": "1/4", "epsilon": "13/32", "horizon": 8, "stride": 2}
        self.assertEqual(registers.run("plan", coarse)["minimum_bits"], 5)
        coarse["family"] = "phase"
        self.assertEqual(registers.run("plan", coarse)["minimum_bits"], 6)
        coarse["epsilon"] = "7/16"
        self.assertIsNone(registers.run("plan", coarse)["minimum_bits"])
        coarse["family"] = "stride"
        self.assertEqual(registers.run("plan", coarse)["minimum_bits"], 5)
        coarse["epsilon"] = "15/32"
        self.assertIsNone(registers.run("plan", coarse)["minimum_bits"])
        coarse["epsilon"] = "1/2"
        self.assertEqual(registers.run("plan", coarse)["minimum_bits"], 0)
        coarse["epsilon"] = "2/5"
        self.assertFalse(registers.run("plan", coarse)["constructible"])

    def test_similarity_register_all_startup_ranks_and_truncated_reflections(self):
        spec = {"family": "similarities", "rho": "1/5", "epsilon": "1/25", "horizon": 1,
                "symbols": 3, "diameter": 1, "separation": "1/5", "initial": "1/3",
                "maps": [{"sign": 1, "offset": 0}, {"sign": -1, "offset": "3/5"}, {"sign": 1, "offset": "4/5"}]}
        start = registers.run("start", spec)
        k = start["plan"]["upper_k"]
        self.assertEqual(k, 2)
        def transform(symbol, x):
            m = spec["maps"][symbol]
            return m["sign"] * x / 5 + Fraction(m["offset"])
        seen = set()
        for n in range(6):
            for word in product(range(3), repeat=n):
                state = start["state"]
                actual = [Fraction(1, 3)]
                for t, symbol in enumerate(word, 1):
                    state = registers.run("step", {"state": state, "event": symbol, "time": t})["state"]
                    actual.append(transform(symbol, actual[-1]))
                seen.add(state["payload"])
                for age in range(min(n, 1) + 1):
                    view = registers.run("query", {"state": state, "age": age, "time": n})
                    target = n - age
                    self.assertEqual(view["symbols_chronological"], list(word[max(0, target-k):target]))
                    self.assertLessEqual(abs(frac(view["value"]) - actual[target]), frac(view["error_bound"]))
                    self.assertEqual(frac(view["error_bound"]), 0 if target <= k else Fraction(1, 25))
                    no_clock = registers.run("query", {"state": state, "age": age})
                    self.assertEqual(no_clock["value"], view["value"])
                    self.assertLessEqual(abs(frac(no_clock["value"]) - actual[target]), frac(no_clock["error_bound"]))
        self.assertEqual(seen, set(range(start["plan"]["upper_states"])))
        for extra in ({"separation": "1/4"}, {"initial": -1}, {"maps": [spec["maps"][0]]*3}):
            with self.assertRaises(ValueError):
                registers.run("start", {**spec, **extra})
        symbolic = {k: v for k, v in spec.items() if k not in ("maps", "initial")}
        state = registers.run("start", symbolic)["state"]
        with self.assertRaisesRegex(ValueError, "age"):
            registers.run("query", {"state": state, "age": 1})
        with self.assertRaisesRegex(ValueError, "time"):
            registers.run("step", {"state": state, "event": 0, "time": 4})
        self.assertNotIn("value", registers.run("query", {"state": state, "age": 0}))

    def test_similarity_bounds_and_strict_endpoint(self):
        args = {"family": "similarities", "rho": "1/2", "epsilon": "1/16", "horizon": 2,
                "symbols": 2, "diameter": "1", "separation": "1/2"}
        result = registers.run("plan", args)
        self.assertEqual((result["lower_k"], result["upper_k"]), (2, 4))
        self.assertEqual((result["lower_states"], result["upper_states"]), (16, 127))
        self.assertEqual((result["lower_bits"], result["upper_bits"]), (4, 7))
        args["epsilon"] = "1/4"
        self.assertEqual(registers.run("plan", args)["lower_bits"], 0)
        args["epsilon"] = "0"
        self.assertTrue(registers.run("plan", args)["no_finite_memory"])

    def test_invalid_inputs_and_clock(self):
        base = {"family": "phase", "rho": "1/4", "epsilon": "13/32", "horizon": 4, "stride": 2}
        state = registers.run("start", base)["state"]
        with self.assertRaisesRegex(ValueError, "stored phase"):
            registers.run("step", {"state": state, "event": 1, "time": 2})
        with self.assertRaises(ValueError):
            registers.run("query", {"state": state, "time": 0, "age": 1})
        with self.assertRaises(ValueError):
            registers.run("step", {"state": state, "event": True, "time": 1})
        with self.assertRaises(ValueError):
            registers.run("query", {"state": {**state, "payload": 1 << state["width"]}, "time": 0, "age": 0})
        for patch in ({"rho": 0.25}, {"rho": "0"}, {"epsilon": "-1"},
                      {"horizon": 3}, {"stride": 0}, {"horizon": -1}):
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                registers.run("plan", {**base, **patch})


if __name__ == "__main__":
    unittest.main()
