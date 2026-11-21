"""Compare whole-message prefixes with production passages on disjoint dialogue questions and annotated long paragraphs."""
import argparse
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import re
import sqlite3

from examples import locomo_retrieval as locomo
from examples.answer_accuracy import Reader, answer_score, digest
from taskmem.conversation import Conversation


def questions(record, bodies, batch=0):
    previous, _, _ = locomo.sample_questions(record, {i: i for i in bodies})
    used = {i for _, i, _, _ in previous}
    groups = {1: [], 2: []}
    for index, case in enumerate(record["qa"]):
        required = set(case.get("evidence") or [])
        if index in used or case["category"] == 5 or not required or not required.issubset(bodies):
            continue
        order = sha256(f"taskmem-passage-v1/{record['sample_id']}/{index}".encode()).hexdigest()
        groups[min(len(required), 2)].append((order, index))
    return sorted(i for group, count in ((1, 8), (2, 4))
                  for _, i in sorted(groups[group])[batch * count:(batch + 1) * count])


def archives(old, new, thread, messages, compare_phrases):
    if compare_phrases:
        return {"terms": Conversation(old, thread, messages, granularity="passages", phrase_search=False),
                "phrases": Conversation(new, thread, messages, granularity="passages")}
    return {"prefix": Conversation(old, thread, messages, granularity="messages"),
            "passage": Conversation(new, thread, messages, granularity="passages", phrase_search=False)}


def compare_dialogue(reader, dataset, batch=0, compare_phrases=False):
    if digest(dataset) != locomo.DATA_SHA256:
        raise ValueError("Use the pinned LoCoMo release")
    cases = []
    for record in sorted(json.loads(dataset.read_bytes()), key=lambda r: r["sample_id"]):
        messages = []
        conversation = record["conversation"]
        for n in sorted(int(k[8:]) for k in conversation if re.fullmatch(r"session_\d+", k)):
            for turn in conversation[f"session_{n}"]:
                text = f"{conversation[f'session_{n}_date_time']} | {turn['speaker']}: {turn['text']}"
                if turn.get("blip_caption"):
                    text += "\n" + turn["blip_caption"]
                messages.append({"id": turn["dia_id"], "kind": "user_message", "text": text})
        bodies = {m["id"]: m["text"] for m in messages}
        with closing(sqlite3.connect("")) as old, closing(sqlite3.connect("")) as new:
            methods = archives(old, new, record["sample_id"], messages, compare_phrases)
            for index in questions(record, bodies, batch):
                case = record["qa"][index]
                scores = {}
                for method, archive in methods.items():
                    matches = archive.search(case["question"], locomo.LIMIT, locomo.BUDGET)["matches"]
                    prediction = reader.answer(case["question"], "\n".join(m["text"] for m in matches))
                    complete = {m["item_id"] for m in matches if m["text"] == bodies[m["item_id"]]}
                    scores[method] = {**answer_score(prediction, [str(case["answer"])], True),
                                      "complete_evidence": set(case["evidence"]).issubset(complete)}
                cases.append({"conversation": record["sample_id"], "index": index, **scores})
    summary = {method: {"exact": sum(c[method]["exact"] for c in cases),
                        "mean_f1": sum(c[method]["f1"] for c in cases) / len(cases),
                        "complete_evidence": sum(c[method]["complete_evidence"] for c in cases)}
               for method in methods}
    return {"dataset_sha256": locomo.DATA_SHA256, "questions": len(cases), "summary": summary, "cases": cases}


def compare_paragraphs(reader, dataset, batch=0, compare_phrases=False):
    expected = "95aa6a52d5d6a735563366753ca50492a658031da74f301ac5238b03966972c9"
    if digest(dataset) != expected:
        raise ValueError("Use SQuAD v1.1 development data")
    cases = []
    for article in json.loads(dataset.read_bytes())["data"]:
        passages = article["paragraphs"]
        messages = [{"id": str(i), "kind": "user_message", "text": p["context"]} for i, p in enumerate(passages)]
        candidates = [(sha256(q["id"].encode()).hexdigest(), i, q) for i, p in enumerate(passages)
                      if len(p["context"]) > 650 for q in p["qas"]]
        with closing(sqlite3.connect("")) as old, closing(sqlite3.connect("")) as new:
            methods = archives(old, new, article["title"], messages, compare_phrases)
            for _, i, case in sorted(candidates)[4 * batch:4 * (batch + 1)]:
                answers = [a["text"] for a in case["answers"]]
                spans = [(a["answer_start"], a["answer_start"] + len(a["text"])) for a in case["answers"]]
                assert all(passages[i]["context"][start:end] == a for (start, end), a in zip(spans, answers))
                scores = {}
                for name, method in methods.items():
                    matches = method.search(case["question"], locomo.LIMIT, locomo.BUDGET)["matches"]
                    prediction = reader.answer(case["question"], "\n".join(m["text"] for m in matches))
                    hit = any(m["item_id"] == str(i) and m["offset"] <= a and b <= m["end_offset"]
                              for m in matches for a, b in spans)
                    scores[name] = {**answer_score(prediction, answers, True), "annotated_span": hit}
                cases.append({"id": case["id"], **scores})
    summary = {name: {"exact": sum(c[name]["exact"] for c in cases),
                      "mean_f1": sum(c[name]["f1"] for c in cases) / len(cases),
                      "annotated_span": sum(c[name]["annotated_span"] for c in cases)}
               for name in methods}
    return {"dataset_sha256": expected, "questions": len(cases), "summary": summary, "cases": cases}


def compare_coding(reader, directory):
    rubric = Path(__file__).resolve().parents[1] / "validation/hill-climb-coding-questions.json"
    cases = []
    for offset, spec in json.loads(rubric.read_bytes()).items():
        row = json.loads((directory / f"row-{offset}.json").read_bytes())["rows"][0]["row"]
        trajectory = row["trajectory"]
        encoded = json.dumps(trajectory, separators=(",", ":"), ensure_ascii=False).encode()
        if sha256(encoded).hexdigest() != spec["trajectory_sha256"] or row["instance_id"] != spec["project"]:
            raise ValueError(f"Unexpected coding trajectory at offset {offset}")
        messages = [{"id": str(i), "kind": "user_message" if event["role"] == "user" else "assistant_message",
                     "text": event["text"]} for i, event in enumerate(trajectory) if event["role"] in ("user", "ai")]
        with closing(sqlite3.connect("")) as old, closing(sqlite3.connect("")) as new:
            methods = archives(old, new, spec["project"], messages, compare_phrases=True)
            for question in spec["questions"]:
                assert question["anchor"] in trajectory[question["item"]]["text"]
                scores = {}
                for name, method in methods.items():
                    matches = method.search(question["question"], locomo.LIMIT, locomo.BUDGET)["matches"]
                    prediction = reader.answer(question["question"], "\n".join(m["text"] for m in matches))
                    hit = any(m["item_id"] == str(question["item"]) and question["anchor"] in m["text"] for m in matches)
                    scores[name] = {**answer_score(prediction, [question["answer"]], False), "annotated_span": hit}
                cases.append({"project": spec["project"], "split": spec["split"], "question": question["question"], **scores})
    return {"cases": cases}


if __name__ == "__main__":
    evaluators = {"locomo": compare_dialogue, "squad": compare_paragraphs}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", choices=[*evaluators, "coding"])
    parser.add_argument("reader", type=Path)
    parser.add_argument("dataset", type=Path)
    parser.add_argument("--phrases", action="store_true")
    parser.add_argument("--batch", type=int, choices=range(6), default=0)
    args = parser.parse_args()
    reader = Reader(args.reader)
    if args.corpus == "coding":
        result = compare_coding(reader, args.dataset)
    else:
        result = evaluators[args.corpus](reader, args.dataset, args.batch, args.phrases)
    print(json.dumps(result, indent=2))
