#!/usr/bin/env python3
"""Live CLI crossover pilot. Replay scoring never invokes a language model."""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / "tests/fixtures/agent_pilot.json"
FOLLOWUP = ROOT / "tests/fixtures/agent_pilot_guided.json"
NAMES = "Orchid Falcon Kestrel Mica Topaz Juniper Comet Fern Cobalt Amber Maple Robin Rowan Iris Aspen Spruce".split()
READS = 3
CHARS = 500
TASK = """Prepare a CI job configuration for each independent request. Only use records returned for that request.
The directory note identifies the project's assignment key. Its current fact names the pool key. The current
pool fact gives the runner label, tests per shard and maximum parallel shards. Reports may be outdated.
Use the minimum shards that fit all tests in one wave. If this exceeds the maximum, use 'defer' and zero
shards. Otherwise use the exact runner label and the calculated shard count. Cite in order the directory,
assignment fact and pool fact sequence numbers. Abstain with null if any evidence is missing.
You choose up to three reads per request. Each read is [id,operation,query] (1–100 query characters). Send one JSON array of reads
per round, with at most one per request. hybrid and lexical search current sources and return up to three
records as [sequence,key or null,text]. In requests listing lookup you may also query one exact key
with lookup. Each read allows 500 compact result characters. The history is frozen. Return one JSON
array in request order, each entry either null or [runner,shards,[directorySeq,assignmentSeq,poolSeq]]."""
HINT = """
Search tip available to both interfaces. If searching by a key, include the expected value type.
For example, search for the assignment key followed by 'pool', and the pool key followed by 'runner'."""


def compact(value):
    return json.dumps(value, separators=(",", ":"))


def digest(value):
    return hashlib.sha256(compact(value).encode()).hexdigest()


def workload(i, reader):
    rng = random.Random((412000 if reader < 2 else 413000) + i)
    name = NAMES[i]
    tests = rng.randrange(45, 220)
    capacity, maximum = rng.randrange(12, 49), rng.randrange(3, 9)

    def key(prefix):
        return f"{prefix}.{rng.getrandbits(32):08x}"

    assignment, previous, pool = key("route"), key("pool"), key("pool")
    runner = key("linux")
    directory = f"Directory: {name} uses assignment {assignment}."
    old = "runner=legacy tests_per_shard=100 max_parallel=1"
    limits = f"runner={runner} tests_per_shard={capacity} max_parallel={maximum}"
    events = [(assignment, previous), (previous, old), (pool, old)]
    updates = [(None, directory), (assignment, pool), (pool, limits)]
    for other in rng.sample([p for p in NAMES if p != name], 3):
        alias, dest = key("route"), key("pool")
        updates.extend([(None, f"Directory: {other} uses assignment {alias}."),
                        (alias, dest), (dest, old)])
    for token in [assignment, pool]:
        for label in ["Queue snapshot", "Migration draft", "Incident report"][:i % 4]:
            updates.append((None, f"{label}: {token} was on legacy."))
    rng.shuffle(updates)
    events.extend(updates)
    templates = [
        "Configure {name} for {tests} tests.",
        "Can we run {tests} checks for {name} in a single wave? Prepare its job.",
        "Size the {name} job. The suite has {tests} tests this time.",
        "The next {tests}-test batch belongs to {name}. Choose its runner and shard count.",
    ]
    question = templates[(i // 4 + 2 * i) % 4].format(name=name, tests=tests)
    evidence = [events.index(item) for item in [(None, directory), (assignment, pool), (pool, limits)]]
    # Independent enumeration of feasible configurations, including exact fits.
    feasible = [n for n in range(1, maximum + 1) if capacity * n >= tests]
    gold = [runner, min(feasible), evidence] if feasible else ["defer", 0, evidence]
    return question, events, gold


def operations(reader, i):
    ops = ["hybrid", "lexical"]
    if (reader + i + i // 4) % 2:
        ops.append("lookup")
    return ops


def packet(reader):
    task = TASK if reader < 2 else TASK + HINT
    return [task, [[i, workload(i, reader)[0], operations(reader, i)] for i in range(len(NAMES))]]


def cli(binary, folder, i, *args):
    result = subprocess.run([binary, "--db", folder / f"{i}.db", "--namespace", "pilot", *args],
                            capture_output=True, check=True, text=True)
    return json.loads(result.stdout)


def prepare(binary, folder, reader):
    folder.mkdir()
    for i in range(len(NAMES)):
        cli(binary, folder, i, "init")
        for seq, (key, value) in enumerate(workload(i, reader)[1]):
            command = ["fact", key, value] if key else ["note", value]
            event = cli(binary, folder, i, *command, "--event-time", str(1760000000 + seq))["event"]
            if [event["seq"], event["key"], event["text"]] != [seq, key, value]:
                raise ValueError("admission mismatch")


def read_round(binary, folder, reader, requests, seen, costs):
    used = set()
    answers = []
    for i, op, query in requests:
        if type(i) is not int or i not in range(len(NAMES)) or i in used:
            raise ValueError("invalid or duplicate request ID")
        if op not in operations(reader, i) or not isinstance(query, str) or not 0 < len(query) <= 100:
            raise ValueError("invalid operation or query")
        used.add(i)
        costs["reads"] += 1
        costs["query_chars"] += len(query)
        if op == "lookup":
            revision = len(workload(i, reader)[1]) - 1
            result = cli(binary, folder, i, "--no-create", "lookup", "--revision", str(revision),
                         "--max-reads", "1", "--", query)
            if result["status"] != "complete" or result["revision"] != revision:
                raise ValueError("lookup mismatch")
            costs["probes"] += result["reads_used"]
            rows = [[m["source_seq"], m["key"], m["value"]] for m in result["evidence"] if m["exists"]]
        else:
            result = cli(binary, folder, i, "--no-create", "recall", "--mode", op, "--limit", "3",
                         "--budget-chars", "1000", "--", query)
            costs["examined"] += result["retrieval"]["examined_records"]
            rows = [[m["seq"], m["key"], m["text"]] for m in result["matches"]
                    if m["active"] and not m["excerpt_truncated"]]
        while len(compact(rows)) > CHARS:
            rows.pop()
        costs["source_chars"] += len(compact(rows))
        seen[i].update(seq for seq, _, _ in rows)
        answers.append([i, rows])
    return answers


def empty_seen():
    return [set() for _ in NAMES]


def interact(binary, folder, reader, requests):
    path = folder / f"reader-{reader}.json"
    log = json.loads(path.read_text()) if path.exists() else []
    if len(log) >= READS:
        raise ValueError("no rounds left")
    answers = read_round(binary, folder, reader, requests, empty_seen(), Counter())
    log.append([requests, digest(answers)])
    path.write_text(json.dumps(log))
    return answers


def score(i, reader, answer, seen):
    if answer is None:
        return "abstained"
    gold = workload(i, reader)[2]
    if compact(answer) != compact(gold):
        return "wrong"
    return "correct" if set(gold[2]) <= seen else "unsupported"


def search_control(binary, folder, mode):
    """Post hoc search with the expected value type included in each query."""
    costs = Counter()
    seen = empty_seen()
    for i, name in enumerate(NAMES):
        def search(text):
            request = [[i, mode, text]]
            return read_round(binary, folder, 0, request, seen, costs)[0][1]

        prefix = f"Directory: {name} uses assignment "
        directory = next((text for _, _, text in search(name) if text.startswith(prefix)), None)
        if directory is None:
            continue
        assignment = directory[len(prefix):].removesuffix(".")
        pool = next((value for _, key, value in search(assignment + " pool")
                     if key == assignment), None)
        if pool is None:
            continue
        search(pool + " runner")
        costs["covered"] += set(workload(i, 0)[2][2]) <= seen[i]
    return costs


def replay(binary, fixture, first_reader):
    print(fixture.name)
    data = json.loads(fixture.read_text())
    totals = [Counter(), Counter()]
    outcomes = [dict(), dict()]
    with tempfile.TemporaryDirectory() as tmp:
        for reader in (first_reader, first_reader + 1):
            folder = Path(tmp) / str(reader)
            prepare(binary, folder, reader)
            if reader == 0:
                for mode in ("lexical", "hybrid"):
                    control = search_control(binary, folder, mode)
                    print(mode, "post hoc coverage", dict(control))
                    if control != data["controls"][mode]:
                        raise ValueError("search control mismatch")
            record = data["sessions"][reader - first_reader]
            if record["packet"] != digest(packet(reader)) or len(record["rounds"]) > READS:
                raise ValueError("packet or round mismatch")
            if len(record["answers"]) != len(NAMES):
                raise ValueError("incomplete session")
            seen = empty_seen()
            for requests, expected in record["rounds"]:
                output = []
                for request in requests:
                    i = request[0]
                    arm = int("lookup" in operations(reader, i))
                    output.extend(read_round(binary, folder, reader, [request], seen, totals[arm]))
                if len({r[0] for r in requests}) != len(requests) or digest(output) != expected:
                    raise ValueError(f"round mismatch for reader {reader}")
            for i, answer in enumerate(record["answers"]):
                arm = int("lookup" in operations(reader, i))
                result = score(i, reader, answer, seen[i])
                outcomes[arm][i] = result
                totals[arm][result] += 1
    for arm, name in enumerate(("search", "search + lookup")):
        print(name, dict(totals[arm]))
    paired = Counter((outcomes[0][i], outcomes[1][i]) for i in range(len(NAMES)))
    print("paired (search, search + lookup)", paired)
    if totals != data["totals"]:
        raise ValueError("aggregate mismatch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "target/debug/taskmem")
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("replay")
    for action in ("prepare", "packet", "read"):
        command = actions.add_parser(action)
        if action != "packet":
            command.add_argument("folder", type=Path)
        command.add_argument("reader", type=int, choices=range(4))
    args = parser.parse_args()
    if args.action == "replay":
        replay(args.binary, FIXTURE, 0)
        replay(args.binary, FOLLOWUP, 2)
    elif args.action == "prepare":
        prepare(args.binary, args.folder, args.reader)
    elif args.action == "packet":
        task, cases = packet(args.reader)
        print(task)
        print(compact(cases))
    else:
        print(compact(interact(args.binary, args.folder, args.reader, json.load(sys.stdin))))


if __name__ == "__main__":
    main()
