"""Behavior and crash-recovery contract for persistent finite-model arenas."""
import hashlib
import multiprocessing
import os
from pathlib import Path
import sqlite3
import struct
import tempfile
import unittest

from taskmem.core import MemoryStore
from taskmem.register_arena import supported


REGISTER = {"family": "full", "rho": "1/4", "epsilon": "13/32", "horizon": 8}
ZERO = {**REGISTER, "epsilon": "1/2"}
LONG = {**REGISTER, "horizon": 300}
MACHINE = {
    "alphabet": ["clean", "found"],
    "old": {"initial": 0, "transitions": [[0, 0]], "outputs": [None]},
    "candidates": [{"initial": 0, "transitions": [[0, 1], [0, 1]], "outputs": ["pass", "review"]}],
}
TEMPORAL = {"kind": "exponential", "rates": ["1/2"], "gains": [1]}


def _contend(path, start, results, worker, rounds):
    try:
        with MemoryStore(path) as store:
            start.wait(15)
            first = store.model_advance("model", 0, 1)
            outcomes = [first["duplicate"]]
            start.wait(15)
            for i in range(rounds):
                while True:
                    version = store.model_read("model")["version"]
                    event = (worker + i) % 2
                    try:
                        result = store.model_advance("model", version, event)
                        if result["duplicate"]:
                            continue
                        outcomes.append(False)
                        break
                    except ValueError as exc:
                        if "stale" not in str(exc):
                            raise
            results.put(("ok", outcomes))
    except BaseException as exc:
        results.put(("error", repr(exc)))


class RegisterArenaTests(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.db = Path(root.name) / "models.sqlite3"

    def sidecar(self, namespace="default"):
        return Path(str(self.db) + ".sidecars") / (hashlib.sha256(namespace.encode()).hexdigest()[:16] + ".tmreg")

    def slot_offset(self, store, name):
        index = store.conn.execute("SELECT slot_index FROM finite_models WHERE namespace=? AND name=?",
                                   (store.namespace, name)).fetchone()[0]
        self.assertIsNotNone(index)
        return index * 128

    @unittest.skipUnless(supported(), "register arena requires flock and positional file I/O")
    def test_multiprocess_overlapping_writes_and_retries(self):
        with MemoryStore(self.db) as store:
            store.model_create("model", "register", REGISTER)
        ctx = multiprocessing.get_context("spawn")
        start = ctx.Barrier(4)
        results = ctx.Queue()
        processes = [ctx.Process(target=_contend, args=(str(self.db), start, results, i, 15)) for i in range(4)]
        for process in processes:
            process.start()
        reports = [results.get(timeout=45) for _ in processes]
        for process in processes:
            process.join(15)
            self.assertEqual(process.exitcode, 0)
        self.assertTrue(all(kind == "ok" for kind, _ in reports), reports)
        self.assertCountEqual([outcomes[0] for _, outcomes in reports], [False, True, True, True])
        with MemoryStore(self.db) as store:
            self.assertEqual(store.model_read("model")["version"], 61)
            with self.assertRaisesRegex(ValueError, "stale"):
                store.model_advance("model", 0, 0)

    @unittest.skipUnless(supported(), "register arena requires flock and positional file I/O")
    def test_slots_crc_torn_latest_and_missing_storage_fail_closed(self):
        with MemoryStore(self.db, "unicode-λ") as store:
            store.model_create("model", "register", REGISTER)
            store.model_advance("model", 0, 1)
            store.model_advance("model", 1, 0)
            offset = self.slot_offset(store, "model")
            before = store.model_read("model", 0)
        path = self.sidecar("unicode-λ")
        self.assertEqual(path.stat().st_mode & 0o777, 0o600)
        with path.open("r+b") as file:
            file.seek(offset)
            slots = file.read(128)
            self.assertEqual(len(slots), 128)
            versions = [struct.unpack_from("<Q", slots, i * 64)[0] for i in range(2)]
            self.assertEqual(sorted(versions), [1, 2])
            for i in range(2):
                slot = slots[i * 64:(i + 1) * 64]
                crc = 0xffffffff
                for byte in slot[:60]:
                    crc ^= byte
                    for _ in range(8):
                        crc = (crc >> 1) ^ (0x82f63b78 if crc & 1 else 0)
                self.assertEqual(struct.unpack_from("<I", slot, 60)[0], crc ^ 0xffffffff)
                self.assertEqual(struct.unpack_from("<I", slot, 8)[0], 9)
                self.assertEqual(struct.unpack_from("<I", slot, 12)[0] & 1, 1)
            newer = versions.index(2)
            file.seek(offset + newer * 64 + 16)
            byte = file.read(1)
            file.seek(-1, os.SEEK_CUR)
            file.write(bytes([byte[0] ^ 1]))
        with MemoryStore(self.db, "unicode-λ") as store:
            self.assertEqual(store.model_read("model")["version"], 1)
            self.assertNotEqual(before["version"], store.model_read("model")["version"])
        with path.open("r+b") as file:
            file.seek(offset)
            file.write(bytes(128))
        with MemoryStore(self.db, "unicode-λ") as store:
            with self.assertRaises((ValueError, OSError, RuntimeError)):
                store.model_read("model")
            with self.assertRaises((ValueError, OSError, RuntimeError)):
                store.model_advance("model", 0, 1)
        path.unlink()
        with MemoryStore(self.db, "unicode-λ") as store:
            with self.assertRaises((ValueError, OSError, RuntimeError)):
                store.model_read("model")
            with self.assertRaises((ValueError, OSError, RuntimeError)):
                store.model_advance("model", 0, 1)
        self.assertFalse(path.exists())

    def test_batch_atomicity_receipts_and_visibility(self):
        with MemoryStore(self.db) as store:
            store.model_create("model", "register", REGISTER)
            with self.assertRaises(ValueError):
                store.model_advance_batch("model", 0, [1, 0, 3, 1])
            self.assertEqual(store.model_read("model")["version"], 0)
            self.assertEqual(store.model_list()["models"][0]["version"], 0)
            self.assertFalse(store.model_advance_batch("model", 0, [1, 0, 1])["duplicate"])
            self.assertTrue(store.model_advance_batch("model", 0, [1, 0, 1])["duplicate"])
            with self.assertRaisesRegex(ValueError, "stale"):
                store.model_advance_batch("model", 0, [1, 0, 0])
            with self.assertRaisesRegex(ValueError, "stale"):
                store.model_advance("model", 2, 1)
            self.assertEqual(store.model_list()["models"][0]["version"], 3)
            self.assertFalse(store.model_advance("model", 3, 0)["duplicate"])
            self.assertTrue(store.model_advance("model", 3, 0)["duplicate"])
            with self.assertRaisesRegex(ValueError, "stale"):
                store.model_advance_batch("model", 3, [0])
        with MemoryStore(self.db) as store:
            self.assertTrue(store.model_advance("model", 3, 0)["duplicate"])
            self.assertFalse(store.model_advance_batch("model", 4, [1])["duplicate"])
            self.assertTrue(store.model_advance_batch("model", 4, [1])["duplicate"])
            with self.assertRaisesRegex(ValueError, "stale"):
                store.model_advance("model", 4, 1)
            self.assertEqual(store.model_read("model")["version"], 5)
            self.assertEqual(store.model_list()["models"][0]["version"], 5)

    def test_sidecar_sqlite_and_memory_parity(self):
        cases = [("register", REGISTER, [1, 0, 1], 0), ("register", ZERO, [1, 0, 1], 0),
                 ("register", LONG, [1, 0, 1], 0), ("machine", MACHINE, ["found", "clean", "found"], 0),
                 ("temporal", TEMPORAL, [1, 0, 1], None)]
        for case, (family, spec, events, query) in enumerate(cases):
            with self.subTest(family=family, spec=spec):
                views = []
                for mode in ("single", "batch"):
                    for path, enabled in ((self.db.parent / f"arena-{case}-{mode}.db", True),
                                          (self.db.parent / f"sqlite-{case}-{mode}.db", False), (":memory:", True)):
                        with MemoryStore(path, use_register_arena=enabled) as store:
                            created = store.model_create("model", family, spec)
                            if mode == "batch":
                                store.model_advance_batch("model", 0, events)
                                self.assertTrue(store.model_advance_batch("model", 0, events)["duplicate"])
                            else:
                                for version, event in enumerate(events):
                                    store.model_advance("model", version, event)
                            views.append((created["payload_bits"], store.model_read("model", query)))
                            if path != ":memory:":
                                slot = store.conn.execute("SELECT slot_index FROM finite_models WHERE name='model'").fetchone()[0]
                                self.assertEqual(slot is not None, enabled and supported() and family != "temporal" and created["payload_bits"] <= 256)
                self.assertTrue(all(view == views[0] for view in views[1:]), views)

    @unittest.skipUnless(supported(), "register arena requires flock and positional file I/O")
    def test_legacy_row_migrates_on_write_and_preserves_retry(self):
        with MemoryStore(self.db, use_register_arena=False) as store:
            store.model_create("legacy", "register", REGISTER)
            store.model_advance("legacy", 0, 1)
            self.assertIsNone(store.conn.execute("SELECT slot_index FROM finite_models WHERE name='legacy'").fetchone()[0])
            store.conn.executescript("""
                ALTER TABLE finite_models RENAME TO upgraded;
                CREATE TABLE finite_models (
                    namespace TEXT NOT NULL, name TEXT NOT NULL, family TEXT NOT NULL, spec_hash TEXT NOT NULL,
                    config TEXT NOT NULL, bits INTEGER NOT NULL, payload BLOB NOT NULL, version INTEGER NOT NULL,
                    last_request TEXT, PRIMARY KEY(namespace,name));
                INSERT INTO finite_models SELECT namespace,name,family,spec_hash,config,bits,payload,version,last_request
                    FROM upgraded;
                DROP TABLE upgraded;
                PRAGMA user_version=3;
            """)
        with MemoryStore(self.db) as store:
            self.assertEqual(store.model_read("legacy")["version"], 1)
            self.assertTrue(store.model_advance("legacy", 0, 1)["duplicate"])
            self.assertFalse(store.model_advance("legacy", 1, 0)["duplicate"])
            self.assertIsNotNone(store.conn.execute("SELECT slot_index FROM finite_models WHERE name='legacy'").fetchone()[0])
            self.assertTrue(store.model_advance("legacy", 1, 0)["duplicate"])
        with MemoryStore(self.db, use_register_arena=False) as store:
            self.assertTrue(store.model_advance("legacy", 1, 0)["duplicate"])
            self.assertEqual(store.model_list()["models"][0]["version"], 2)
            with self.assertRaisesRegex(sqlite3.IntegrityError, "arena"):
                store.conn.execute("UPDATE finite_models SET version=1 WHERE name='legacy'")

    def test_machine_output_is_independent_of_cached_catalogue(self):
        candidate = {**MACHINE["candidates"][0], "outputs": [{"items": []}, {"items": ["found"]}]}
        with MemoryStore(self.db) as store:
            store.model_create("model", "machine", {**MACHINE, "candidates": [candidate]})
            store.model_read("model", 0)["answer"]["output"]["items"].append("caller edit")
            self.assertEqual(store.model_read("model", 0)["answer"]["output"], {"items": []})


if __name__ == "__main__":
    unittest.main()
