"""Replay the recorded public search and read actions and check each reader's cited text."""
import argparse
from contextlib import ExitStack, closing
from hashlib import sha256
import json
from pathlib import Path
import sqlite3

from taskmem.conversation import Conversation


def evidence_digest(excerpts):
    pairs = sorted(set((str(item), text) for item, text in excerpts))
    return sha256(json.dumps(pairs, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()


def replay(project, cases, directory):
    offset = project["row_offset"]
    if project["format"] == "dataset_row":
        row = json.loads((directory / f"row-{offset}.json").read_bytes())["rows"][0]["row"]
        prefix = ""
    else:
        row = json.loads((directory / f"public-{offset}.json").read_bytes())
        prefix = f"{offset}."
    trajectory = row["trajectory"]
    encoded = json.dumps(trajectory, separators=(",", ":"), ensure_ascii=False).encode()
    if row["instance_id"] != project["instance_id"] or sha256(encoded).hexdigest() != project["trajectory_sha256"]:
        raise ValueError(f"Unexpected public trajectory at offset {offset}")
    messages = [{"id": prefix + str(i), "kind": "assistant_message" if item["role"] == "ai" else "user_message",
                 "text": item["text"]} for i, item in enumerate(trajectory) if item["role"] in ("ai", "user")]
    with ExitStack() as stack:
        modes = {"messages"} | {s["action"]["mode"] for c in cases for s in c["steps"] if s["action"]["mode"] != "read"}
        archives = {mode: Conversation(stack.enter_context(closing(sqlite3.connect(""))), row["instance_id"],
                                       messages, granularity=mode, phrase_search=project["phrase_search"])
                    for mode in modes}
        for case in cases:
            evidence = []
            for step in case["steps"]:
                action = step["action"]
                if action["mode"] == "read":
                    source = action["source"]
                    if not any(item == source for item, _ in evidence):
                        raise ValueError(f"Read of unseen source on {case['id']}")
                    body = archives["messages"].exact(source)["text"]
                    start = action["offset"]
                    if not 0 <= start <= len(body):
                        raise ValueError(f"Invalid read offset on {case['id']}")
                    evidence.append((source, body[start:start + 2000]))
                else:
                    results = archives[action["mode"]].search(action["query"], 4, 2000)
                    evidence.extend((m["item_id"], m["text"]) for m in results["matches"])
                if evidence_digest(evidence) != step["cumulative_evidence_sha256"]:
                    raise ValueError(f"Different evidence on {case['id']} at {action}")
                answer = step["response"]
                if answer["answer"] == "UNKNOWN":
                    if answer["source"] is not None or answer["quote"] is not None:
                        raise ValueError(f"Unsupported abstention format on {case['id']}")
                elif not answer["quote"] or not any(item == answer["source"] and answer["quote"] in text
                                                     for item, text in evidence):
                    raise ValueError(f"Citation does not occur in the stated excerpt on {case['id']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=Path, help="Directory containing the six row-OFFSET.json trajectories")
    parser.add_argument("controls", type=Path, help="Directory containing the three public-OFFSET.json controls")
    parser.add_argument("--timeline", action="store_true", help="Replay the revised final actions and paired first-open searches")
    args = parser.parse_args()
    receipt = Path(__file__).resolve().parents[1] / "validation" / "agent-evidence-followup.json"
    report = json.loads(receipt.read_bytes())
    if args.timeline:
        study = json.loads(receipt.with_name("chronological-recall.json").read_bytes())
        if sha256(receipt.read_bytes()).hexdigest() != study["previous_receipt_sha256"]:
            raise ValueError("The chronological study requires the original follow-up receipt")
        for case in report["cases"]:
            if case["id"] in study["final_actions"]:
                case["steps"][-1] = study["final_actions"][case["id"]]
        report["cases"].extend(study["paired_public_traces"])
    for project in report["projects"]:
        cases = [c for c in report["cases"] if c["row_offset"] == project["row_offset"]]
        inputs = args.rows if project["format"] == "dataset_row" else args.controls
        replay(project, cases, inputs)
    print(f"Verified evidence and quotations for {len(report['cases'])} public traces.")
