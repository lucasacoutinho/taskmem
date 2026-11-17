"""Synthetic evidence-contract benchmark; no language-model or semantic claims.

All policies receive the same typed admissions and structured questions. A read
unit is one inspected candidate record OR one authoritative key probe. Ranking
scans and index construction are measured separately, not hidden in that cap.
The direct keyed baseline naturally benefits from the task's explicit keys.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import platform
import random
import re
import sqlite3
import statistics
import sys
import tempfile
import time
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from taskmem.core import MemoryStore
from taskmem.features import embed, encoder_fingerprint

POLICIES = (
    "keyed_contract", "archive_scan", "bm25_verified", "hash_vector_verified",
    "bm25_unverified_control",
)
SOUND_POLICIES = set(POLICIES) - {"bm25_unverified_control"}
ABSTENTION_LOSS = 0.25
TOKEN = re.compile(r"\w+", re.UNICODE)


def canonical(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(value):
    return hashlib.sha256(canonical(value).encode()).hexdigest()


def state_at(events, revision):
    """Independent event-log oracle: no calls to TaskMem query implementation."""
    state = {}
    for event in events:
        if event["seq"] <= revision and event["kind"] == "fact":
            state[event["key"]] = event
    return state


def matches(claim, event):
    if "equals" in claim:
        return event is not None and event["text"] == claim["equals"]
    return (event is not None) == claim["exists"]


def truth(events, question):
    state = state_at(events, question["revision"])
    return all(matches(claim, state.get(claim["key"])) for claim in question["claims"])


def make_workload(seed=1729, entities=12):
    """Three update phases; query labels are obtained only from the log oracle."""
    rng = random.Random(seed)
    events, checkpoints, questions = [], {}, []

    def add(kind, key, text):
        seq = len(events)
        events.append({"seq": seq, "kind": kind, "key": key, "text": text,
                       "source": f"fixture://event/{seq}", "event_time": 1700000000 + seq})

    def key(i, field):
        return f"service/{i:02d}/{field}"

    for i in range(entities):
        add("fact", key(i, "status"), "enabled")
        add("fact", key(i, "region"), "east")
        add("fact", key(i, "owner"), f"team-{i % 3}")
    # Ordinary notes can mention exact keys and values without asserting facts.
    order = list(range(entities))
    rng.shuffle(order)
    for i in order:
        add("note", None, f"{key(i, 'status')} enabled enabled example only")
        add("note", None, f"{key(i, 'region')} east east example only")
    checkpoints["initial"] = len(events) - 1

    for i in range(entities):
        add("fact", key(i, "status"), "disabled")
        if i % 2 == 0:
            add("fact", key(i, "region"), "west")
    for i in reversed(order):
        add("note", None, f"{key(i, 'status')} enabled archived example")
    checkpoints["corrected"] = len(events) - 1

    for i in range(entities):
        add("fact", key(i, "status"), "maintenance")
        add("fact", key(i, "owner"), f"team-{(i + 1) % 3}")
    for i in order:
        add("note", None, f"{key(i, 'status')} disabled disabled historical example")
        add("note", None, f"{key(i, 'owner')} team-{i % 3} historical example")
    checkpoints["current"] = len(events) - 1

    def ask(category, revision, claims):
        q = {"id": f"q{len(questions):03d}", "category": category,
             "revision": revision, "claims": claims}
        q["expected"] = truth(events, q)
        questions.append(q)

    for phase, revision in checkpoints.items():
        state = state_at(events, revision)
        for i in range(entities):
            active = state[key(i, "status")]["text"]
            ask(f"{phase}_value", revision, [{"key": key(i, "status"), "equals": active}])
            wrong = "enabled" if active != "enabled" else "disabled"
            ask(f"{phase}_correction", revision, [{"key": key(i, "status"), "equals": wrong}])
        for i in range(0, entities, 3):
            bundle = [{"key": key(i, f), "equals": state[key(i, f)]["text"]}
                      for f in ("status", "region", "owner")]
            ask(f"{phase}_bundle_true", revision, bundle)
            bad = [dict(c) for c in bundle]
            bad[-1]["equals"] = "unrecorded-owner"
            ask(f"{phase}_bundle_false", revision, bad)
            # A repeated key must not consume another authoritative probe.
            ask(f"{phase}_repeated_key", revision,
                [bundle[0], {"key": bundle[0]["key"], "exists": True}])
            ask(f"{phase}_absence", revision,
                [{"key": key(i, "missing"), "exists": False}])
            ask(f"{phase}_missing_value", revision,
                [{"key": key(i, "missing"), "equals": "anything"}])
    ask("empty_conjunction", -1, [])
    ask("empty_history_absence", -1, [{"key": key(0, "status"), "exists": False}])
    return {"schema": "taskmem.contract-workload.v1", "seed": seed,
            "entities": entities, "events": events, "checkpoints": checkpoints,
            "questions": questions}


def document(event):
    # Every baseline receives the same explicit key metadata and source text.
    return ((event["key"] or "") + " " + event["text"]).strip()


def query_text(question):
    return " ".join(c["key"] + " " + str(c.get("equals", "exists"))
                    for c in question["claims"])


class RoutingIndex:
    """Simple, reproducible full-scan BM25 and fixed lexical-hash baselines."""
    def __init__(self, events, revision):
        self.events = [e for e in events if e["seq"] <= revision]
        self.docs = [document(e) for e in self.events]
        started = time.perf_counter()
        self.counts = [Counter(TOKEN.findall(d.casefold())) for d in self.docs]
        self.lengths = [sum(c.values()) for c in self.counts]
        self.avg_length = sum(self.lengths) / max(1, len(self.lengths))
        self.df = Counter(t for c in self.counts for t in c)
        self.bm25_build_seconds = time.perf_counter() - started
        started = time.perf_counter()
        self.vectors = [embed(d) for d in self.docs]
        self.vector_build_seconds = time.perf_counter() - started

    def rank(self, text, mode):
        n = len(self.events)
        if mode == "bm25":
            tokens = list(dict.fromkeys(TOKEN.findall(text.casefold())))
            scores = []
            for i, counts in enumerate(self.counts):
                score = 0.0
                for token in tokens:
                    tf = counts.get(token, 0)
                    if tf:
                        idf = math.log1p((n - self.df[token] + 0.5) / (self.df[token] + 0.5))
                        denominator = tf + 1.2 * (0.25 + 0.75 * self.lengths[i] / max(1, self.avg_length))
                        score += idf * tf * 2.2 / denominator
                scores.append((score, self.events[i]["seq"], self.events[i]))
        else:
            vector = embed(text)
            scores = [(sum(a*b for a,b in zip(vector, stored)), event["seq"], event)
                      for stored, event in zip(self.vectors, self.events)]
        scores.sort(key=lambda row: (-row[0], -row[1]))
        return [row[2] for row in scores]

    def costs(self):
        return {"records": len(self.events), "bm25_build_seconds": self.bm25_build_seconds,
                "vector_build_seconds": self.vector_build_seconds,
                "bm25_serialized_equivalent_bytes": len(canonical(self.counts).encode()),
                "vectors_serialized_equivalent_bytes": len(canonical(self.vectors).encode()),
                "feature_space": encoder_fingerprint(),
                "resident_memory_measured": False}


def evidence_item(key, event):
    return {"key": key, "exists": event is not None,
            "value": event["text"] if event else None,
            "source_id": event.get("id") if event else None,
            "source_seq": event["seq"] if event else None,
            "source": event["source"] if event else None}


def partial_answer(claims, evidence):
    missing = False
    for claim in claims:
        item = evidence.get(claim["key"])
        if item is None:
            missing = True
        elif "equals" in claim:
            if not item["exists"] or item["value"] != claim["equals"]:
                return False
        elif item["exists"] != claim["exists"]:
            return False
    return None if missing else True


def result(answer, evidence, candidate_reads=0, key_probes=0, routing_records=0):
    return {"answer": answer, "evidence": list(evidence.values()),
            "candidate_reads": candidate_reads, "key_probes": key_probes,
            "read_units": candidate_reads + key_probes,
            "routing_scored_records": routing_records}


def run_policy(store, index, question, budget, policy):
    claims, revision = question["claims"], question["revision"]
    if policy == "keyed_contract":
        observed = store.verify(claims, max_reads=min(128, budget), revision=revision)
        assert observed["revision"] == revision
        out = result(observed["answer"], {e["key"]: e for e in observed["evidence"]},
                     key_probes=observed["reads_used"])
        out["engine_status"] = observed["status"]
        return out
    if not claims:
        return result(True, {})
    required = set(c["key"] for c in claims)
    evidence, latest_seen = {}, {}
    candidates = probes = 0
    if policy == "archive_scan":
        ordered = list(reversed(index.events))
        ranked = 0
    else:
        ordered = index.rank(query_text(question), "hash" if policy == "hash_vector_verified" else "bm25")
        ranked = len(ordered)
    exhausted = True
    for event in ordered:
        if candidates + probes == budget:
            exhausted = False
            break
        candidates += 1
        key = event["key"]
        if event["kind"] != "fact" or key not in required:
            continue
        if key not in latest_seen or event["seq"] > latest_seen[key]["seq"]:
            latest_seen[key] = event
        if key not in evidence:
            if policy in {"archive_scan", "bm25_unverified_control"}:
                evidence[key] = evidence_item(key, event)
            elif candidates + probes < budget:
                verified = store.lookup([key], max_reads=1, revision=revision)
                assert verified["revision"] == revision and verified["status"] == "complete"
                probes += verified["reads_used"]
                evidence[key] = verified["evidence"][0]
        answer = partial_answer(claims, evidence)
        if answer is not None:
            return result(answer, evidence, candidates, probes, ranked)
    if exhausted:
        # Complete archive coverage supports absence; ranked traversal needs the
        # maximum sequence among observed facts, independent of rank order.
        for key in required:
            evidence[key] = evidence_item(key, latest_seen.get(key))
    return result(partial_answer(claims, evidence), evidence, candidates, probes, ranked)


def audit_result(events, question, observed, budget, require_sound=True):
    """Validate returned witnesses against raw fixtures, independently of SQL."""
    assert 0 <= observed["read_units"] <= budget, "Read-unit cap exceeded"
    expected = truth(events, question)
    answer = observed["answer"]
    if require_sound:
        state = state_at(events, question["revision"])
        witnesses = {}
        for item in observed["evidence"]:
            actual = evidence_item(item["key"], state.get(item["key"]))
            for field, value in actual.items():
                assert item[field] == value, f"Invalid witness {field}: {item} != {actual}"
            witnesses[item["key"]] = item
        if answer is not None:
            assert answer == expected, "Certified answer disagrees with event-log oracle"
            assert partial_answer(question["claims"], witnesses) == answer, "Evidence is insufficient"
    return {"correct": answer is not None and answer == expected,
            "wrong": answer is not None and answer != expected,
            "unresolved": answer is None}


def summarize(rows):
    result_rows = []
    for policy in POLICIES:
        for budget in sorted(set(row["budget"] for row in rows)):
            selected = [r for r in rows if r["policy"] == policy and r["budget"] == budget]
            n = len(selected)
            correct = sum(r["correct"] for r in selected)
            wrong = sum(r["wrong"] for r in selected)
            unresolved = sum(r["unresolved"] for r in selected)
            result_rows.append({"policy": policy, "budget": budget, "queries": n,
                "correct": correct, "wrong": wrong, "unresolved": unresolved,
                "coverage": (correct + wrong) / n, "accuracy_all_queries": correct / n,
                "selective_accuracy": correct / (correct + wrong) if correct + wrong else None,
                "risk": (wrong + ABSTENTION_LOSS * unresolved) / n,
                "mean_read_units": statistics.mean(r["read_units"] for r in selected),
                "mean_candidate_reads": statistics.mean(r["candidate_reads"] for r in selected),
                "mean_key_probes": statistics.mean(r["key_probes"] for r in selected),
                "mean_routing_scored_records": statistics.mean(r["routing_scored_records"] for r in selected),
                "median_seconds": statistics.median(r["elapsed_seconds"] for r in selected)})
    return result_rows


def distortion_example():
    a = [(-.5, math.sqrt(.75)), (.5, math.sqrt(.75))]
    b = [(-.05, -math.sqrt(.9975))] * 50
    c = [(.05, -math.sqrt(.9975))] * 50
    points = a+b+c
    def evaluate(groups):
        means = [tuple(sum(p[k] for p in g)/len(g) for k in range(2)) for g in groups]
        distortion = sum(sum(sum((p[k]-mean[k])**2 for k in range(2)) for p in group)
                         for group,mean in zip(groups,means)) / len(points)
        answer = sum(len(group)*abs(mean[0]) for group,mean in zip(groups,means))/len(points)
        for group, mean in zip(groups, means):
            for p in group:
                own = math.dist(p,mean)
                assert all(own <= math.dist(p,other)+1e-14 for other in means)
        return {"distortion": distortion, "estimate": answer}
    actual = sum(abs(p[0]) for p in points)/len(points)
    old, new = evaluate([a,b,c]), evaluate([[a[0]],[a[1]],b+c])
    for item in (old,new):
        item["absolute_error"] = abs(item["estimate"]-actual)
        item["lipschitz_bound"] = math.sqrt(item["distortion"])
        assert item["absolute_error"] <= item["lipschitz_bound"]
    assert math.isclose(new["distortion"], old["distortion"]/2)
    assert math.isclose(new["absolute_error"], 5*old["absolute_error"])
    return {"points":102,"clusters":3,"task":"mean(abs(x)); 1-Lipschitz",
            "true_answer":actual,"before":old,"after":new,
            "all_points_unit_norm":all(math.isclose(math.hypot(*p),1) for p in points),
            "nearest_centroid_partitions_checked":True}


def mixed_revision_example():
    with MemoryStore(":memory:", namespace="mixed-revision") as store:
        store.note("on", kind="fact", key="A")
        old_a = store.lookup(["A"], revision=0)["answer"]["A"]
        store.note("off", kind="fact", key="A")
        store.note("on", kind="fact", key="B")
        new_b = store.lookup(["B"], revision=2)["answer"]["B"]
        claims = [{"key":"A","equals":"on"},{"key":"B","equals":"on"}]
        answers = [store.verify(claims,revision=r)["answer"] for r in range(3)]
        mixed = old_a == "on" and new_b == "on"
        assert mixed and answers == [False,False,False]
    return {"unversioned_combination":mixed,"pinned_revision_answers":answers,
            "interpretation":"The mixed conjunction is true at no stored revision."}


def write_reports(output, report, paper_output=None):
    summary = report["summary"]
    lines = ["# Typed evidence-contract diagnostic", "",
             "This is a deterministic synthetic contract/resource evaluation, not an LLM or semantic-memory benchmark.", "",
             f"Queries: {report['workload']['queries']}; events: {report['workload']['events']}; seed: {report['workload']['seed']}.",
             "All policies receive identical typed keys, values, and query clauses. The typed keyed baseline has direct access to those keys.", "",
             "A read unit is a candidate-record inspection or authoritative key probe. Routing scans, index construction, serialized index sizes, and wall time are reported separately; equal read caps do not imply equal total work.", "",
             "| Policy | Budget | Correct | Wrong | Unresolved | Coverage | Risk | Mean reads | Mean routing records |",
             "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for r in summary:
        lines.append(f"| {r['policy']} | {r['budget']} | {r['correct']} | {r['wrong']} | {r['unresolved']} | {r['coverage']:.3f} | {r['risk']:.3f} | {r['mean_read_units']:.2f} | {r['mean_routing_scored_records']:.2f} |")
    lines.extend(["", "Risk = wrong / queries + 0.25 × unresolved / queries. Coverage includes wrong answers; therefore coverage alone is not a correctness metric.", "",
                  "Every sound policy's returned witness and answer was checked against an independent raw-event-log oracle. The unverified control is deliberately excluded from soundness assertions and may return stale answers.", "",
                  "The archive scan reads newest first and only establishes absence after complete coverage. BM25 uses k1=1.2, b=0.75 and ranks the full revision prefix; the vector policy uses the fixed 128-dimensional lexical hash encoder, not learned semantic embeddings. Both verified routes charge an additional key probe to establish the candidate's value at the selected revision. All methods may short-circuit on a false conjunction literal.", "",
                  "Wall times are one local run including routing and query work, without uncertainty estimates or performance claims. No extractor, reader model, Codex session, automatic invocation, summary generation, e-means optimization, learned retrieval policy, or external benchmark was evaluated.", "",
                  "## Analytic diagnostics", "", "The included unit-vector example halves distortion while increasing a supported query's error fivefold. The mixed-revision example combines two individually valid records into a conjunction true at no revision; every pinned query returns false.", ""])
    (output/"SUMMARY.md").write_text("\n".join(lines), encoding="utf-8")
    if paper_output:
        selected_budgets = [b for b in (1,4,16,256) if any(r["budget"] == b for r in summary)]
        labels = {"keyed_contract":"Keyed contract", "archive_scan":"Archive scan",
                  "bm25_verified":"BM25 + verification", "hash_vector_verified":"Hash vector + verification",
                  "bm25_unverified_control":"BM25 unverified control"}
        tex = [r"\section{Measured typed-contract diagnostic}\label{sec:measured-contract}",
               "The reproducible synthetic workload contains " + str(report["workload"]["events"]) + " admitted records and " + str(report["workload"]["queries"]) + " grounded queries at four revision prefixes (including the empty prefix). It uses explicit keys, exact string equality and existence predicates, corrections, missing keys, repeated-key clauses, and three-key conjunctions. All policies receive the same typed admissions and questions. There is no learned extractor or language-model reader.",
               r"The read cap counts candidate-record inspections plus authoritative key probes. Full routing scans and index construction are additional work, reported in the machine-readable results. Equal read caps are not equal-total-work comparisons. Risk is $(n_{\rm wrong}+0.25n_{\rm unresolved})/n$. Coverage includes wrong answers.",
               r"\begin{center}\small\begin{tabular}{@{}lrrrrr@{}}\toprule",
               r"Policy & Cap & Correct & Wrong & Unresolved & Risk\\\midrule"]
        for r in summary:
            if r["budget"] in selected_budgets:
                tex.append(f"{labels[r['policy']]} & {r['budget']} & {r['correct']} & {r['wrong']} & {r['unresolved']} & {r['risk']:.3f}\\\\")
        tex.extend([r"\bottomrule\end{tabular}\end{center}",
                    "Every returned answer and witness from the four sound policies was checked against a separate event-log oracle. The unverified lexical control is deliberately allowed to fail; its results illustrate why retrieval of an old matching record does not establish current validity. The ordinary keyed baseline performs strongly because query keys are already supplied. This experiment validates restricted contracts and exposes resource differences; it does not establish a new retrieval policy or an improvement in language-agent memory.",
                    r"The benchmark additionally checks the 102-point distortion counterexample and a mixed-revision conjunction that is true at no individual revision. Source code, fixture, source hashes, per-query outcomes, operation counts, storage measurements and single-run timings are retained under \texttt{benchmarks/}. Wall times are descriptive local measurements without repeated-run uncertainty estimates. Official e-means, learned embeddings, live Codex memory use, relational joins, source extraction and external benchmark performance remain unmeasured."])
        Path(paper_output).write_text("\n".join(tex)+"\n", encoding="utf-8")


def run(output, seed=1729, entities=12, budgets=(0,1,2,4,8,16,64,256), paper_output=None):
    output = Path(output)
    output.mkdir(parents=True, exist_ok=False)
    workload = make_workload(seed, entities)
    fixture_hash = digest(workload)
    (output/"fixture.json").write_text(json.dumps(workload,indent=2)+"\n",encoding="utf-8")
    rows = []
    with tempfile.TemporaryDirectory(prefix="taskmem-contract-benchmark-") as folder:
        db = Path(folder)/"memory.sqlite3"
        started = time.perf_counter()
        with MemoryStore(db, namespace="benchmark") as store:
            for event in workload["events"]:
                result = store.note(event["text"], kind=event["kind"], key=event["key"],
                                    source=event["source"], event_time=event["event_time"],
                                    idempotency_key=f"fixture-{event['seq']}")
                assert result["seq"] == event["seq"] and not result["duplicate"]
                event["id"] = result["id"]
            admission_seconds = time.perf_counter()-started
            revisions = sorted(set(q["revision"] for q in workload["questions"]))
            indexes = {r:RoutingIndex(workload["events"],r) for r in revisions}
            for question in workload["questions"]:
                for budget in budgets:
                    for policy in POLICIES:
                        started = time.perf_counter()
                        observed = run_policy(store,indexes[question["revision"]],question,budget,policy)
                        elapsed = time.perf_counter()-started
                        evaluation = audit_result(workload["events"],question,observed,budget,policy in SOUND_POLICIES)
                        rows.append({"query_id":question["id"],"category":question["category"],
                                     "revision":question["revision"],"expected":question["expected"],
                                     "policy":policy,"budget":budget,"elapsed_seconds":elapsed,
                                     **observed,**evaluation})
            store.conn.execute("PRAGMA wal_checkpoint(TRUNCATE)")
            store_bytes = sum(p.stat().st_size for p in Path(folder).iterdir() if p.is_file())
            db_bytes = db.stat().st_size
        index_costs = {str(r):index.costs() for r,index in indexes.items()}
    source_paths = ["benchmarks/run_contracts.py","taskmem/core.py","taskmem/evidence.py","taskmem/features.py"]
    report = {"schema":"taskmem.contract-evaluation.v1", "recorded_at_utc":datetime.now(timezone.utc).isoformat(),
              "environment":{"python":platform.python_version(),"sqlite":sqlite3.sqlite_version,
                             "platform":platform.platform()},
              "source_sha256":{p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in source_paths},
              "workload":{"seed":seed,"entities":entities,"events":len(workload["events"]),
                          "queries":len(workload["questions"]),"fixture_sha256":fixture_hash,
                          "budgets":list(budgets),"checkpoints":workload["checkpoints"]},
              "cost_model":{"read_unit":"candidate record inspection or authoritative key probe",
                            "routing_work_outside_cap":True,"equal_total_work":False,
                            "abstention_loss":ABSTENTION_LOSS,"timing_repeats":1},
              "storage":{"database_file_bytes":db_bytes,"database_and_open_sidecars_bytes":store_bytes,
                         "admitted_fixture_json_bytes":(output/"fixture.json").stat().st_size,
                         "admission_seconds":admission_seconds,"indexes_by_revision":index_costs},
              "summary":summarize(rows),"distortion_counterexample":distortion_example(),
              "mixed_revision_counterexample":mixed_revision_example(),
              "certificate_audit":{"sound_policy_cases":sum(r["policy"] in SOUND_POLICIES for r in rows),
                                   "all_passed":True},
              "limitations":["Synthetic typed tasks only; no semantic or external-world correctness guarantee.",
                             "Same typed admissions for all; no extraction advantage comparison.",
                             "Logical read caps exclude metadata, ranking scans, builds, CPU and physical I/O.",
                             "One local timing run; no inferential speed claim.",
                             "No learned policy, official e-means, LLM reader, or live Codex session evaluated."]}
    with (output/"outcomes.jsonl").open("w",encoding="utf-8") as stream:
        for row in rows:
            stream.write(canonical(row)+"\n")
    (output/"results.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    write_reports(output,report,paper_output)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir",required=True,help="Fresh directory; an existing attempt is never overwritten")
    parser.add_argument("--seed",type=int,default=1729)
    parser.add_argument("--entities",type=int,default=12)
    parser.add_argument("--budgets",default="0,1,2,4,8,16,64,256")
    parser.add_argument("--paper-output",help="Optional generated LaTeX result section")
    args = parser.parse_args()
    budgets = tuple(sorted(set(int(x) for x in args.budgets.split(","))))
    if args.entities < 3 or not budgets or budgets[0] < 0:
        parser.error("entities must be >=3 and budgets must be nonnegative")
    report = run(args.output_dir,args.seed,args.entities,budgets,args.paper_output)
    print(json.dumps({"output_dir":args.output_dir,"workload":report["workload"],
                      "certificate_audit":report["certificate_audit"],
                      "summary":report["summary"]},indent=2))


if __name__ == "__main__":
    main()
