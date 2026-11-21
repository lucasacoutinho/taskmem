"""Replay the frozen lcode probes through the source-backed retrieval policy."""
from contextlib import closing
import json
from pathlib import Path
import sqlite3
import sys

from examples.answer_accuracy import Reader, answer_score, digest
from taskmem.conversation import Conversation, status_question


def evaluate(reader, items, notes, rubric, granularity="messages", *, phrase_search=True):
    if items[-1]["id"] != rubric["last_item"]:
        raise ValueError("Unexpected transcript cutoff")
    checks = {c["query_item"]: dict(c["support"]) for c in rubric["check_ins"]}
    scores = {}
    with closing(sqlite3.connect("")) as conn:
        chronological = Conversation(conn, rubric["thread_id"], [], granularity=granularity, phrase_search=phrase_search)
        for item in items:
            if item["id"] in checks:
                assert status_question(item["text"])
                matches = chronological.search(item["text"], 4, 2000, status=True)["matches"]
                scores[item["id"]] = any(m["item_id"] in checks[item["id"]] and
                                         checks[item["id"]][m["item_id"]] in m["text"] for m in matches)
            if item["text"].strip() and item["kind"] in ("assistant_message", "user_message"):
                chronological.add(item["id"], item["kind"], None, item["text"])
        for note in notes:
            chronological.add(None, note["kind"], note["seq"], note["text"])
        facts = []
        for case in rubric["cases"]:
            matches = chronological.search(case["question"], 4, 2000)["matches"]
            prediction = reader.answer(case["question"], "\n".join(m["text"] for m in matches))
            score = answer_score(prediction, case["answers"], False)
            facts.append({"id": case["id"], **score, "prediction": prediction,
                          "references": [m.get("item_id", m.get("seq")) for m in matches]})
    return {"status_evidence": scores, "factual_answers": facts, "exact": sum(q["exact"] for q in facts),
            "mean_f1": sum(q["f1"] for q in facts) / len(facts), "source_limit": 4, "budget_chars": 2000}


if __name__ == "__main__":
    inputs, weights = map(Path, sys.argv[1:3])
    namespace = sys.argv[3]
    transcript = inputs / "thread.json"
    questions = Path("validation/lcode-accuracy-questions.json")
    baseline = json.loads(Path("validation/lcode-answer-accuracy.json").read_bytes())
    if digest(transcript) != baseline["thread_sha256"] or digest(questions) != baseline["rubric_sha256"]:
        raise ValueError("Use the transcript and questions from the frozen baseline.")
    with closing(sqlite3.connect((inputs / "archive.sqlite3").resolve().as_uri() + "?mode=ro", uri=True)) as db:
        db.row_factory = sqlite3.Row
        notes = list(db.execute("""SELECT seq,kind,text FROM events e WHERE namespace=? AND kind!='redacted'
            AND (kind!='fact' OR EXISTS (SELECT 1 FROM facts f WHERE f.namespace=e.namespace AND f.event_id=e.id))
            ORDER BY seq""", (namespace,)))
    if len(notes) != baseline["saved_notes"]:
        raise ValueError("The repository snapshot does not match the frozen note count.")
    mode = sys.argv[4] if len(sys.argv) > 4 else "messages"
    result = evaluate(Reader(weights), json.loads(transcript.read_bytes()), notes, json.loads(questions.read_bytes()),
                      "passages" if mode == "unigram_passages" else mode, phrase_search=mode != "unigram_passages")
    print(json.dumps(result, indent=2))
