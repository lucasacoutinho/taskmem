"""Tests for Path A: binary BLOB vectors, O(1) namespace_state, and .tmidx mmap sidecars."""
from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import random
import sqlite3
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from taskmem.core import APPLICATION_ID, DIMENSION, SCHEMA_VERSION, MemoryStore
from taskmem.features import embed, encoder_fingerprint
from taskmem.prototypes import build_snapshot
from taskmem.sidecar_index import (
    FOOTER_SIZE,
    HEADER_SIZE,
    build_tmidx,
    cgl_merge_intervals,
    compute_cluster_intervals,
    harmonic_weight_hi,
    parse_and_validate_header,
    search_tmidx_buffer,
    search_tmidx_file,
)

PROJECT_ROOT = Path(__file__).resolve().parents[1]


class IntervalCertificateTests(unittest.TestCase):
    def test_cancellation_free_variance_on_large_offset(self):
        # Naive Q - S^2/N cancels to 0.0 in binary64 on {1e8 - 1, 1e8 + 1}.
        iv = compute_cluster_intervals([[1e8 - 1.0], [1e8 + 1.0]], [1.0, 1.0], dim=1)
        self.assertLessEqual(iv["c_lo"][0], 1e8)
        self.assertGreaterEqual(iv["c_hi"][0], 1e8)
        self.assertGreaterEqual(iv["m2_hi"], 2.0)
        self.assertLess(iv["m2_hi"] - 2.0, 1e-12)
        var_hi = iv["m2_hi"] / iv["weight_lo"]
        self.assertGreaterEqual(var_hi, 1.0)
        self.assertLess(var_hi - 1.0, 1e-12)

    def test_overflow_free_harmonic_weight_and_equal_centroid_merge_at_2_600(self):
        w = 2.0 ** 600
        h = harmonic_weight_hi(w, w)
        self.assertTrue(math.isfinite(h))
        self.assertGreaterEqual(h, 2.0 ** 599)
        self.assertLessEqual(h, w)

        a = {"weight_lo": w, "weight_hi": w, "c_lo": [5.0, -3.0], "c_hi": [5.0, -3.0], "m2_hi": 0.0}
        b = {"weight_lo": w, "weight_hi": w, "c_lo": [5.0, -3.0], "c_hi": [5.0, -3.0], "m2_hi": 0.0}
        merged = cgl_merge_intervals(a, b)
        self.assertEqual(merged["m2_hi"], 0.0)
        self.assertTrue(math.isfinite(merged["weight_hi"]))
        self.assertEqual(merged["c_lo"], [5.0, -3.0])
        self.assertEqual(merged["c_hi"], [5.0, -3.0])

    def test_cgl_merge_conservatively_bounds_exact_rational_distortion(self):
        rng = random.Random(2026)
        for _ in range(15):
            pts_a = [[rng.randint(-10, 10) / 4.0 for _ in range(3)] for _ in range(4)]
            pts_b = [[rng.randint(-10, 10) / 4.0 for _ in range(3)] for _ in range(5)]
            w_a = [rng.randint(1, 5) / 2.0 for _ in pts_a]
            w_b = [rng.randint(1, 5) / 2.0 for _ in pts_b]
            iv_a = compute_cluster_intervals(pts_a, w_a, 3)
            iv_b = compute_cluster_intervals(pts_b, w_b, 3)
            merged = cgl_merge_intervals(iv_a, iv_b)

            all_pts = pts_a + pts_b
            all_w = [Fraction(w) for w in (w_a + w_b)]
            total_w = sum(all_w)
            exact_c = [sum(w * Fraction(p[d]) for w, p in zip(all_w, all_pts)) / total_w for d in range(3)]
            exact_m2 = sum(
                w * sum((Fraction(p[d]) - exact_c[d]) ** 2 for d in range(3))
                for w, p in zip(all_w, all_pts)
            )
            self.assertLessEqual(merged["weight_lo"], float(total_w))
            self.assertGreaterEqual(merged["weight_hi"], float(total_w))
            for d in range(3):
                self.assertLessEqual(merged["c_lo"][d], float(exact_c[d]))
                self.assertGreaterEqual(merged["c_hi"][d], float(exact_c[d]))
            self.assertGreaterEqual(merged["m2_hi"], float(exact_m2))


class SidecarFormatAndStoreTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="taskmem-sidecar-test-")
        self.addCleanup(self.temp.cleanup)
        self.db = Path(self.temp.name) / "memory.sqlite3"

    def open(self, namespace="default"):
        return MemoryStore(self.db, namespace=namespace)

    def test_tmidx_search_matches_exhaustive_and_prunes_groups(self):
        rng = random.Random(77)
        vecs = [[rng.randrange(-6, 7) / 4.0 for _ in range(8)] for _ in range(40)]
        vecs += [vecs[0], vecs[0]]
        recs = [{"id": i + 1, "text": "", "created_at": float(i * 100), "vector": v} for i, v in enumerate(vecs)]
        snap = build_snapshot(recs, k=8, seed=3, epochs=3, batch_size=8)
        payload, _sha, _summary = build_tmidx(
            snap,
            revision=len(recs) - 1,
            state_version=len(recs),
            feature_version="test-feat-v1",
            seq_by_id={r["id"]: i for i, r in enumerate(recs)},
        )
        sidecar = Path(self.temp.name) / "test.tmidx"
        sidecar.write_bytes(payload)

        meta = parse_and_validate_header(
            payload,
            expected_revision=len(recs) - 1,
            expected_state_version=len(recs),
            expected_feature_version="test-feat-v1",
            verify_full_sha256=True,
        )
        self.assertEqual(meta["record_count"], len(recs))

        for _ in range(10):
            q = [rng.uniform(-2.0, 2.0) for _ in range(8)]
            exhaustive = sorted((math.dist(q, r["vector"]), r["id"]) for r in recs)
            for k in (0, 1, 5, 50):
                res_file = search_tmidx_file(
                    sidecar,
                    q,
                    k=k,
                    expected_revision=len(recs) - 1,
                    expected_state_version=len(recs),
                    expected_feature_version="test-feat-v1",
                )
                res_buf = search_tmidx_buffer(payload, q, k=k)
                self.assertEqual(res_file["matches"], res_buf["matches"])
                self.assertTrue(res_file["exact"])
                self.assertEqual([(m["distance"], m["id"]) for m in res_file["matches"]], exhaustive[:k])

    def test_metric_recall_skips_full_sqlite_row_scan_and_sidecar_contains_no_prose(self):
        secret_tokens = [f"uniquemarker_{i:03d}" for i in range(30)]
        with self.open() as store:
            for i, tok in enumerate(secret_tokens):
                store.note(f"Note {i}: {tok} about topic {i % 5} and item {i}.")
            built = store.consolidate(k=6, seed=1, epochs=2)
            self.assertTrue(built["published"])
            self.assertEqual(built["format_version"], 1)
            self.assertGreater(built["sidecar_bytes"], 0)

            # Sidecar directory holds one .tmidx file and zero event prose.
            sidecars = list((Path(str(self.db) + ".sidecars")).glob("*.tmidx"))
            self.assertEqual(len(sidecars), 1)
            raw_sidecar = sidecars[0].read_bytes()
            for tok in secret_tokens:
                self.assertNotIn(tok.encode("utf-8"), raw_sidecar)

            # Verify stored events.vector is binary BLOB (8 * DIMENSION bytes).
            vtype, vlen = store.conn.execute(
                "SELECT typeof(vector), length(vector) FROM events LIMIT 1"
            ).fetchone()
            self.assertEqual((vtype, vlen), ("blob", DIMENSION * 8))

            # Fresh metric recall must NOT call _rows() (no full-table SQLite scan).
            with patch.object(store, "_rows", side_effect=AssertionError("_rows should not run on fresh sidecar")):
                recalled = store.recall("uniquemarker_007 topic 2", limit=4, mode="metric")
            self.assertEqual(recalled["retrieval"]["index_status"], "fresh")
            self.assertTrue(recalled["retrieval"]["ranking_exact"])
            self.assertEqual(recalled["retrieval"]["source_count"], 30)
            self.assertEqual(len(recalled["matches"]), 4)
            self.assertIn("uniquemarker_007", recalled["text"])

    def test_in_memory_database_uses_binary_tmidx_blob_seamlessly(self):
        with MemoryStore(":memory:") as store:
            for i in range(12):
                store.note(f"In-memory source {i} about orbital mechanics {i % 3}.")
            built = store.consolidate(k=4, seed=0, epochs=2)
            self.assertTrue(built["published"])
            with patch.object(store, "_rows", side_effect=AssertionError("_rows should not run")):
                res = store.recall("orbital mechanics", limit=3, mode="metric")
            self.assertEqual(res["retrieval"]["index_status"], "fresh")
            self.assertTrue(res["retrieval"]["ranking_exact"])
            self.assertEqual(len(res["matches"]), 3)

    def test_corrupted_sidecar_is_rejected_and_falls_back_cleanly(self):
        with self.open() as store:
            for i in range(8):
                store.note(f"Record {i} about calibration matrix {i}.")
            store.consolidate(k=3, seed=0, epochs=1)
            sidecar = next((Path(str(self.db) + ".sidecars")).glob("*.tmidx"))
            original = bytearray(sidecar.read_bytes())

            # Corrupt footer magic.
            bad = bytearray(original)
            bad[-FOOTER_SIZE + 32 : -FOOTER_SIZE + 40] = b"BADMAGIC"
            sidecar.write_bytes(bytes(bad))
            with self.assertRaises(ValueError):
                search_tmidx_file(sidecar, embed("calibration", dim=DIMENSION))
            # Store falls back to exact exhaustive scan rather than crashing.
            fallback = store.recall("calibration matrix 3", limit=2, mode="metric")
            self.assertTrue(fallback["retrieval"]["ranking_exact"])
            self.assertEqual(len(fallback["matches"]), 2)

            # Truncated header fails explicitly.
            with self.assertRaises(ValueError):
                parse_and_validate_header(bytes(original[: HEADER_SIZE - 1]))

    def test_revise_redact_and_scrub_remove_sidecars_and_orphans(self):
        with self.open() as store:
            store.note("Alpha note with secret obsidianfox9911.")
            store.note("Beta note for clustering.")
            store.consolidate(k=2, seed=0, epochs=1)
            sdir = Path(str(self.db) + ".sidecars")
            self.assertEqual(len(list(sdir.glob("*.tmidx"))), 1)

            # Plant an orphan .tmidx and .tmp file.
            orphan_idx = sdir / "orphan.v0.deadbeef.tmidx"
            orphan_tmp = sdir / ".stale.tmp"
            orphan_idx.write_bytes(b"orphan-data")
            orphan_tmp.write_bytes(b"tmp-data")

            red = store.redact(0)
            self.assertTrue(red["index_invalidated"])
            self.assertTrue(red["storage_scrub"]["complete"])
            self.assertEqual(list(sdir.glob("*.tmidx")), [])
            self.assertEqual(list(sdir.glob("*.tmp")), [])

    def test_legacy_v2_database_upgrades_to_v3_and_compacts_json_vectors(self):
        # Construct an authentic schema v2 SQLite database with TEXT JSON vectors.
        conn = sqlite3.connect(self.db)
        try:
            conn.execute("""CREATE TABLE events (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                namespace TEXT NOT NULL, seq INTEGER NOT NULL,
                text TEXT NOT NULL, kind TEXT NOT NULL, fact_key TEXT,
                source TEXT, tags TEXT NOT NULL, pinned INTEGER NOT NULL,
                event_time REAL NOT NULL, created_at REAL NOT NULL,
                supersedes INTEGER REFERENCES events(id),
                idempotency_key TEXT, request_hash TEXT NOT NULL,
                vector TEXT NOT NULL, feature_version TEXT NOT NULL,
                UNIQUE(namespace,seq), UNIQUE(namespace,idempotency_key))""")
            conn.execute("""CREATE TABLE facts (
                namespace TEXT NOT NULL, fact_key TEXT NOT NULL,
                event_id INTEGER NOT NULL REFERENCES events(id),
                PRIMARY KEY(namespace,fact_key))""")
            conn.execute("""CREATE TABLE summaries (
                namespace TEXT NOT NULL, lo INTEGER NOT NULL, hi INTEGER NOT NULL,
                text TEXT NOT NULL, source_digest TEXT NOT NULL, updated_at REAL NOT NULL,
                PRIMARY KEY(namespace,lo,hi))""")
            conn.execute("""CREATE TABLE snapshots (
                namespace TEXT PRIMARY KEY, revision INTEGER NOT NULL,
                feature_version TEXT NOT NULL, data TEXT NOT NULL, created_at REAL NOT NULL)""")
            vec_json = json.dumps(embed("legacy quantum optics note", dim=DIMENSION))
            fv = encoder_fingerprint(DIMENSION)
            conn.execute(
                """INSERT INTO events(namespace,seq,text,kind,fact_key,source,tags,pinned,
                   event_time,created_at,supersedes,idempotency_key,request_hash,vector,feature_version)
                   VALUES('default',0,'legacy quantum optics note','note',NULL,NULL,'[]',0,
                   100.0,100.0,NULL,NULL,'legacy-hash-0',?,?)""",
                (vec_json, fv),
            )
            conn.execute(
                "INSERT INTO snapshots(namespace,revision,feature_version,data,created_at) VALUES('default',0,?,'{}',100.0)",
                (fv,),
            )
            conn.execute(f"PRAGMA application_id={APPLICATION_ID}")
            conn.execute("PRAGMA user_version=2")
            conn.commit()
        finally:
            conn.close()

        with self.open() as store:
            st = store.stats()
            self.assertEqual(st["schema_version"], SCHEMA_VERSION)
            self.assertEqual(st["source_count"], 1)
            self.assertEqual(st["source_revision"], 0)
            # Legacy v2 snapshot is treated as stale until re-consolidated.
            self.assertEqual(st["index_status"], "stale")
            # Reading legacy TEXT vector works transparently before compaction.
            hit = store.recall("quantum optics", mode="metric")
            self.assertEqual(len(hit["matches"]), 1)
            self.assertIn("legacy quantum optics", hit["text"])

            # Compacting converts TEXT vector to BLOB.
            comp = store.compact_vectors(vacuum=True)
            self.assertEqual(comp["converted"], 1)
            vtype = store.conn.execute("SELECT typeof(vector) FROM events WHERE seq=0").fetchone()[0]
            self.assertEqual(vtype, "blob")

            # Consolidating replaces legacy snapshot with TMIDX001 sidecar.
            built = store.consolidate(k=1)
            self.assertTrue(built["published"])
            self.assertEqual(store.stats()["index_status"], "fresh")

    def test_sidecar_runs_without_site_packages(self):
        program = (
            "import json, sys; "
            "sys.path.insert(0, sys.argv[1]); "
            "from taskmem.core import MemoryStore; "
            "store = MemoryStore(sys.argv[2]); "
            "store.note('stdlib sidecar alpha'); "
            "store.note('stdlib sidecar beta'); "
            "store.consolidate(k=2); "
            "res = store.recall('alpha', mode='metric'); "
            "print(json.dumps({'status': res['retrieval']['index_status'], 'n': len(res['matches'])}))"
        )
        completed = subprocess.run(
            [sys.executable, "-I", "-S", "-c", program, str(PROJECT_ROOT), str(Path(self.temp.name) / "iso.sqlite3")],
            capture_output=True, text=True, timeout=20,
        )
        self.assertEqual(completed.returncode, 0, completed.stdout + completed.stderr)
        out = json.loads(completed.stdout)
        self.assertEqual(out, {"status": "fresh", "n": 2})


if __name__ == "__main__":
    unittest.main()
