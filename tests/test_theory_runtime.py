from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from fractions import Fraction
from math import log2
from pathlib import Path
import sqlite3
import tempfile
import unittest

from taskmem import theory
from taskmem.core import MemoryStore


def ratio(value):
    return Fraction(value["numerator"], value["denominator"])


class TheoryRuntimeTests(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.db = Path(root.name) / "memory.sqlite3"

    def test_similarity_state_is_packed_across_reconnect(self):
        spec = {"family": "similarities", "rho": "1/5", "epsilon": "1/25", "horizon": 1,
                "diameter": 1, "separation": "1/5", "symbols": 3}
        with MemoryStore(self.db) as store:
            info = store.model_create("addresses", "register", spec)
            self.assertEqual((info["payload_bits"], info["payload_bytes"]), (6, 1))
            for version, symbol in enumerate([2, 0, 1, 2]):
                store.model_advance("addresses", version, symbol)
        with MemoryStore(self.db) as store:
            self.assertTrue(store.model_advance("addresses", 3, 2)["duplicate"])
            self.assertEqual(store.model_read("addresses", 1)["answer"]["symbols_chronological"], [0, 1])
            with self.assertRaises(ValueError):
                store.model_advance("addresses", 4, 3)
            self.assertEqual(store.model_read("addresses")["version"], 4)

    def test_temporal_stream_reopens_and_matches_direct_convolution(self):
        spec = {"kind": "exponential", "rates": ["1/2", "-1/3"], "gains": [1, -2]}
        events = [2, "-1/4", -3, "5/11"]
        with MemoryStore(self.db) as store:
            store.model_create("signal", "temporal", spec)
            self.assertFalse(store.model_create("signal", "temporal", spec)["created"])
            self.assertEqual(store.model_read("signal")["answer"], {"dimension": 2, "output": "0"})
            with self.assertRaisesRegex(ValueError, "no finite realization"):
                store.model_create("inverse", "temporal", {"kind": "inverse_age"})
        for i, event in enumerate(events):
            with MemoryStore(self.db) as store:
                self.assertFalse(store.model_advance("signal", i, event)["duplicate"])
                self.assertTrue(store.model_advance("signal", i, event)["duplicate"])
                expected = sum(Fraction(x) * (Fraction(1, 2)**j - 2*Fraction(-1, 3)**j)
                               for j, x in enumerate(reversed(events[:i+1])))
                view = store.model_read("signal")
                self.assertEqual(Fraction(view["answer"]["output"]), expected)
                stored = store.conn.execute("SELECT length(payload) FROM finite_models").fetchone()[0]
                self.assertEqual(view["payload_bits"], 8*stored)
                self.assertEqual(view["payload_bytes"], stored)
        with MemoryStore(self.db) as store:
            for invalid in (True, [], "1/0", 2**257):
                with self.assertRaises(ValueError):
                    store.model_advance("signal", len(events), invalid)
            with self.assertRaisesRegex(ValueError, "omit query"):
                store.model_read("signal", 1)
            self.assertEqual(store.model_read("signal")["version"], len(events))
            store.model_create("empty", "temporal", {"kind": "window", "width": 0})
            store.model_advance("empty", 0, -5)
            self.assertEqual(store.model_read("empty")["answer"], {"dimension": 0, "output": "0"})
        with MemoryStore(self.db, "other") as store:
            self.assertEqual(store.model_list()["models"], [])

    def test_demand_information_bound_and_codebook(self):
        errors = []
        for bits in range(5):
            result = theory.run("register", "indexed", {"n": 4, "bits": bits})
            error = result["fano_error_lower_bound_numerical"]
            errors.append(error)
            if 0 < bits < 4:
                self.assertAlmostEqual(1 + error * log2(error) + (1-error)*log2(1-error), bits / 4)
            codebook = result["exact"]
            self.assertLessEqual(len(set(codebook["decoded_word_by_input"])), 2**bits)
            self.assertEqual(ratio(codebook["average_error"]), Fraction(sum(
                (word ^ decoded).bit_count() for word, decoded in enumerate(codebook["decoded_word_by_input"])), 64))
            self.assertLessEqual(error, float(ratio(codebook["average_error"])) + 1e-14)
        self.assertEqual(errors, sorted(errors, reverse=True))
        self.assertEqual((errors[0], errors[-1]), (0.5, 0))
        age = theory.run("register", "resolution", {"rho": "1/2", "width": 2, "age_probabilities": ["1/2", 0, "1/2"]})
        self.assertEqual(ratio(age["expected_squared_error_upper_bound"]), (Fraction(1, 64) + Fraction(1, 4))/2)
        with self.assertRaises(ValueError):
            theory.run("register", "plan", {"family": "full", "rho": "1e999999999", "epsilon": 0, "horizon": 0})

    def test_register_storage_is_fixed_width_with_public_and_private_clock(self):
        spec = {"rho": "1/4", "epsilon": "13/32", "horizon": 8, "stride": 2}
        history = [1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1]
        expected = [Fraction()]
        for bit in history:
            expected.append(expected[-1] / 4 + Fraction(3 * bit, 4))
        for family, bits in (("stride", 5), ("phase", 6)):
            with MemoryStore(self.db, "X") as store:
                created = store.model_create(family, "register", {**spec, "family": family})
                self.assertEqual((created["payload_bits"], created["payload_bytes"]), (bits, 1))
                for version, bit in enumerate(history):
                    self.assertEqual(store.model_advance(family, version, bit)["version"], version + 1)
            with MemoryStore(self.db, "X", create=False) as store:
                self.assertEqual(store.export(), [])
                for age in range(9):
                    answer = store.model_read(family, age)["answer"]
                    self.assertLessEqual(abs(ratio(answer["value"]) - expected[-age-1]), Fraction(13, 32))
            with MemoryStore(self.db, "Y") as store:
                self.assertEqual(store.model_list()["models"], [])
                with self.assertRaisesRegex(ValueError, "Unknown"):
                    store.model_read(family)
        with MemoryStore(self.db, "X") as store:
            page = store.model_list(1)
            self.assertEqual(page["next_after"], "phase")
            self.assertEqual(store.model_list(after="phase")["models"][0]["name"], "stride")
            self.assertEqual(store.wake()["available_models"], store.model_list())
            for family in ("full", "phase", "stride"):
                name = family + "-constant"
                self.assertEqual(store.model_create(name, "register", {**spec, "family": family, "epsilon": "1/2"})["payload_bytes"], 0)
                for version in range(3):
                    store.model_advance(name, version, 1)
                self.assertEqual(ratio(store.model_read(name, 2)["answer"]["value"]), Fraction(1, 2))

    def test_free_clock_is_only_required_by_public_sampler(self):
        spec = {"rho": "1/4", "epsilon": "13/32", "horizon": 8, "stride": 2}
        for family in ("phase", "full", "stride"):
            state = theory.run("register", "start", {**spec, "family": family})["state"]
            for t, bit in enumerate([0, 1, 1, 0, 1, 0], 1):
                args = {"state": state, "event": bit}
                timed = theory.run("register", "step", {**args, "time": t})["state"]
                if family == "stride":
                    with self.assertRaisesRegex(ValueError, "time"):
                        theory.run("register", "step", args)
                else:
                    self.assertEqual(theory.run("register", "step", args)["state"], timed)
                    query = {"state": timed, "age": 1}
                    self.assertEqual(theory.run("register", "query", query), theory.run("register", "query", {**query, "time": t}))
                state = timed

    def test_atomic_retry_reopen_and_correlated_migration(self):
        base = {"initial": 0, "transitions": [[0, 0]], "outputs": [None]}
        last = {"initial": 0, "transitions": [[0, 1], [0, 1]], "outputs": ["pass", "needs-review"]}
        spec = {"alphabet": ["clean", "found"], "old": base, "candidates": [last, last]}
        with MemoryStore(self.db) as store:
            self.assertEqual(store.model_create("checks", "machine", spec)["payload_bits"], 1)
            self.assertFalse(store.model_create("checks", "machine", spec)["created"])
            with self.assertRaisesRegex(ValueError, "different configuration"):
                store.model_create("checks", "machine", {**spec, "candidates": [base]})
            with self.assertRaisesRegex(ValueError, "alphabet"):
                store.model_advance("checks", 0, "invalid")
        def advance(_):
            with MemoryStore(self.db) as connection:
                return connection.model_advance("checks", 0, "found")["duplicate"]
        with ThreadPoolExecutor(2) as pool:
            self.assertCountEqual(pool.map(advance, range(2)), [False, True])
        with MemoryStore(self.db) as store:
            for candidate in (0, 1):
                self.assertEqual(store.model_read("checks", candidate)["answer"], {"state": 1, "output": "needs-review"})
            with self.assertRaisesRegex(ValueError, "stale"):
                store.model_advance("checks", 0, "clean")
            self.assertEqual(store.model_advance("checks", 1, "clean")["version"], 2)
            with self.assertRaisesRegex(ValueError, "stale"):
                store.model_advance("checks", 0, "found")
            self.assertEqual(store.model_read("checks", 0)["answer"]["state"], 0)

    def test_keyed_certificate_and_upgrade_without_inferred_authority(self):
        with MemoryStore(self.db, "Y") as store:
            store.note("You may push in Y.")
            self.assertEqual(store.read_fact("git.push")["status"], "absent")
            seq = store.note("first", "fact", key="policy")["seq"]
            latest = store.note("second", "fact", key="policy", source="unit://review")["seq"]
            answer = store.read_fact("policy", 6)
            self.assertEqual((answer["text"], answer["witness"]["seq"]), ("second", latest))
            short = store.read_fact("policy", 5)
            self.assertEqual((short["status"], short["required_chars"], short["chars"]), ("abstain", 6, 0))
            self.assertNotIn("text", short)
            store.redact(latest)
            self.assertEqual(store.read_fact("policy")["status"], "absent")
            self.assertNotEqual(seq, latest)
        with closing(sqlite3.connect(self.db)) as db, db:
            db.execute("DROP TABLE finite_models")
        with MemoryStore(self.db, "Y", create=False) as store:
            self.assertEqual(store.model_list()["models"], [])
            self.assertEqual(store.zoom(0)["items"][0]["text"], "You may push in Y.")

    def test_export_is_relocatable_and_preserves_existing_files(self):
        dst = self.db.parent / "proofs"
        theory.export_project(dst)
        self.assertEqual(theory.catalog()["lean_modules"], sorted(p.stem for p in (dst / "CausalMemory").glob("*.lean")))
        self.assertTrue((dst / "scripts/check-wsl").stat().st_mode & 0o100)
        self.assertTrue((dst / "scripts/Audit.lean").is_file())
        (dst / "keep").write_text("original")
        with self.assertRaisesRegex(ValueError, "new directory"):
            theory.export_project(dst)
        self.assertEqual((dst / "keep").read_text(), "original")
