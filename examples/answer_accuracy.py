"""Score a fixed local extractive reader with TaskMem recall on two recorded workloads."""
import argparse
from collections import Counter
from contextlib import closing
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path
import re
import sqlite3
import string
import sys
from unittest.mock import patch

import numpy as np
import onnxruntime as ort
from tokenizers import Tokenizer

from examples import locomo_retrieval as locomo
from taskmem.core import MemoryStore


MODEL_HASH = "fb134f63a53c22ce070ccaedd3a299b57ed546e71ab391579e418e8d0bd69ee6"
TOKENIZER_HASH = "343989712a36cd8b253efeaf8baf6a08b9d2583f78e395e83832e8ee9f8d8ee1"
MODES = ("auto", "lexical", "bm25")
AS_OF = 1795138550  # Replay immediately after the fifth saved project source.


def digest(path):
    with path.open("rb") as f:
        return sha256(f.read()).hexdigest()


class Reader:
    def __init__(self, model_dir):
        model, tokenizer = model_dir / "model.onnx", model_dir / "tokenizer.json"
        if digest(model) != MODEL_HASH or digest(tokenizer) != TOKENIZER_HASH:
            raise ValueError("The ONNX model or tokenizer differs from the recorded reader.")
        options = ort.SessionOptions()
        options.intra_op_num_threads = options.inter_op_num_threads = 1
        options.log_severity_level = 3
        self.model = ort.InferenceSession(str(model), options, providers=["CPUExecutionProvider"])
        self.tokenizer = Tokenizer.from_file(str(tokenizer))
        self.tokenizer.enable_truncation(384, stride=96, strategy="only_second")

    @lru_cache(maxsize=128)
    def answer(self, question, context):
        if not context.strip():
            return ""
        encoding = self.tokenizer.encode(question, context)
        best, span = float("-inf"), ""
        for window in [encoding, *encoding.overflowing]:
            ids = np.asarray([window.ids], dtype=np.int64)
            start, end = self.model.run(None, {"input_ids": ids, "attention_mask": np.ones_like(ids)})
            positions = [i for i, seq in enumerate(window.sequence_ids) if seq == 1]
            if not positions:
                continue
            for i in positions:
                stop = min(i + 30, positions[-1] + 1)
                j = i + int(end[0, i:stop].argmax())
                score = float(start[0, i] + end[0, j])
                if score > best:
                    best = score
                    span = context[window.offsets[i][0]:window.offsets[j][1]]
        return span


def tokens(text, public):
    text = text.casefold()
    if public:
        clean = text.translate(str.maketrans("", "", string.punctuation))
        return re.sub(r"\b(a|an|the)\b", " ", clean).split()
    # Preserve ratios and theorem numbers. Ignore case and formatting around them.
    return re.findall(r"\d+(?:[/.]\d+)*|[^\W\d_]+", re.sub(r"(?<=\d),(?=\d{3}\b)", "", text))


def answer_score(prediction, aliases, public):
    pred = tokens(prediction, public)
    exact, f1 = False, 0.0
    for alias in aliases:
        gold = tokens(alias, public)
        exact |= pred == gold
        overlap = sum((Counter(pred) & Counter(gold)).values())
        if overlap:
            f1 = max(f1, 2 * overlap / (len(pred) + len(gold)))
    return {"exact": exact, "f1": round(f1, 8)}


def recall(store, question, mode):
    return store.recall(question, mode=mode, limit=locomo.LIMIT, budget_chars=locomo.BUDGET)["matches"]


def joined(matches):
    return "\n".join(m["text"] for m in matches)


def summarize(cases):
    policies = cases[0]["scores"]
    return {policy: {
        "questions": len(cases),
        "exact": sum(q["scores"][policy]["exact"] for q in cases),
        "mean_f1": round(sum(q["scores"][policy]["f1"] for q in cases) / len(cases), 5),
    } for policy in policies}


def public_cases(reader, dataset):
    if digest(dataset) != locomo.DATA_SHA256:
        raise ValueError("Expected the pinned LoCoMo release.")
    results = []
    for n, record in enumerate(sorted(json.loads(dataset.read_bytes()), key=lambda r: r["sample_id"])):
        with MemoryStore(":memory:") as store:
            sources = locomo.archive(store, record["conversation"])
            archive = {e["seq"]: e["text"] for e in store.export()}
            selected, _, _ = locomo.sample_questions(record, sources)
            for _, index, question, evidence in selected:
                gold = [str(record["qa"][index]["answer"])]
                scores = {}
                for mode in MODES:
                    ms = recall(store, question, mode)
                    score = answer_score(reader.answer(question, joined(ms)), gold, True)
                    score["full_evidence"] = evidence.issubset({m["seq"] for m in ms if not m["excerpt_truncated"]})
                    scores[mode] = score
                oracle = "\n".join(archive[seq] for seq in sorted(evidence))
                scores["cited_turns"] = answer_score(reader.answer(question, oracle), gold, True)
                results.append({"conversation": record["sample_id"], "index": index,
                                "split": "first" if n < 5 else "held_out",
                                "sources": len(evidence), "scores": scores})
                if len(evidence) == 1:
                    store.learn_recall(question, next(iter(evidence)), str(index),
                                       limit=locomo.LIMIT, budget_chars=locomo.BUDGET)
        print(record["sample_id"], file=sys.stderr, flush=True)
    return {"dataset_sha256": locomo.DATA_SHA256, "all": summarize(results),
            "held_out": summarize([q for q in results if q["split"] == "held_out"]), "cases": results}


def check_in(store, question, sources, references):
    targets = {}
    for source, excerpt in references:
        seq, text = sources[source]
        if excerpt not in text:
            raise ValueError("Reference passage missing from prior conversation.")
        targets[seq] = excerpt
    result = {}
    latest = sorted(store.export(), key=lambda event: event["seq"], reverse=True)[:locomo.LIMIT]
    for mode in (*MODES, "latest"):
        if mode == "latest":
            matches = store._pack(latest, locomo.BUDGET, locomo.HEADING)["items"]
        else:
            matches = recall(store, question, mode)
        result[mode] = any(m["seq"] in targets and targets[m["seq"]] in m["text"] for m in matches)
    return result


def project_cases(reader, transcript, questions, snapshot, namespace):
    items = json.loads(transcript.read_bytes())
    spec = json.loads(questions.read_bytes())
    if items[-1]["id"] != spec["last_item"] or len({i["id"] for i in items}) != len(items):
        raise ValueError("Supply the chronological transcript through the recorded last message.")
    results = []
    check_ins = {c["query_item"]: c["support"] for c in spec["check_ins"]}
    status_scores = {}
    with MemoryStore(":memory:") as replay, MemoryStore(":memory:", namespace) as saved:
        # Copy from a read-only connection so initialization and feedback cannot touch the source.
        with closing(sqlite3.connect(snapshot.resolve().as_uri() + "?mode=ro", uri=True)) as db:
            db.backup(saved.conn)
        saved._initialize()
        by_id = {}
        for i, item in enumerate(items):
            if item["kind"] not in ("user_message", "assistant_message") or not item["text"].strip():
                continue
            status_query = item["kind"] == "user_message" and re.fullmatch(
                r"(?:so+\?|how is it going\?|so\? are we finished\?)", item["text"].strip(), re.IGNORECASE)
            if bool(status_query) != (item["id"] in check_ins):
                raise ValueError("The rubric must label every matching user check-in.")
            if status_query:
                status_scores[item["id"]] = check_in(replay, item["text"], by_id, check_ins[item["id"]])
            seq = replay.note(item["text"], event_time=AS_OF - len(items) + i)["seq"]
            by_id[item["id"]] = (seq, item["text"])
        notes = {r["seq"]: r["text"] for r in saved.export()}
        observations = saved.conn.execute("SELECT count(*) FROM recall_feedback_v1 WHERE namespace=?",
                                          (namespace,)).fetchone()[0]
        if set(notes) != set(range(5)) or observations != 2:
            raise ValueError("Supply the pre-evaluation snapshot with five notes and two feedback observations.")
        for q in spec["cases"]:
            question, aliases = q["question"], q["answers"]
            cited = by_id[q["source"]][1]
            if not any(" ".join(tokens(a, False)) in " ".join(tokens(cited, False)) for a in aliases):
                raise ValueError("Reference answer absent from cited transcript message: " + q["id"])
            for seq, anchor in q["saved_support"]:
                if anchor not in notes[seq]:
                    raise ValueError("Reference passage absent from saved note: " + q["id"])
            scores = {}
            for name, store in (("saved", saved), ("transcript", replay)):
                for mode in MODES:
                    ms = recall(store, question, mode)
                    score = answer_score(reader.answer(question, joined(ms)), aliases, False)
                    if name == "saved":
                        score["support_delivered"] = any(m["seq"] == seq and anchor in m["text"]
                                                         for seq, anchor in q["saved_support"] for m in ms)
                    scores[name + "_" + mode] = score
            scores["cited_message"] = answer_score(reader.answer(question, cited), aliases, False)
            results.append({"id": q["id"], "in_saved_notes": bool(q["saved_support"]), "scores": scores})
    return {"thread_sha256": digest(transcript), "rubric_sha256": digest(questions),
            "saved_notes": len(notes), "feedback_observations": observations,
            "transcript_messages": len(by_id), "all": summarize(results), "cases": results,
            "verbatim_check_ins": status_scores}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reader", type=Path, required=True)
    sub = parser.add_subparsers(dest="workload", required=True)
    public = sub.add_parser("locomo")
    public.add_argument("dataset", type=Path)
    project = sub.add_parser("lcode")
    project.add_argument("transcript", type=Path)
    project.add_argument("snapshot", type=Path)
    project.add_argument("namespace")
    project.add_argument("--questions", type=Path, default=Path("validation/lcode-accuracy-questions.json"))
    args = parser.parse_args()
    reader = Reader(args.reader)
    with patch("taskmem.core.time.time", return_value=AS_OF):
        if args.workload == "locomo":
            result = public_cases(reader, args.dataset)
        else:
            result = project_cases(reader, args.transcript, args.questions, args.snapshot, args.namespace)
    result["reader_sha256"] = MODEL_HASH
    result["limit"] = locomo.LIMIT
    result["budget_chars"] = locomo.BUDGET
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
