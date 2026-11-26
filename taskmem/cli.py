"""Standard-library command line adapter for TaskMem."""

from __future__ import annotations

import argparse
from datetime import datetime
from importlib import resources
import json
import math
import os
from pathlib import Path
import sqlite3
import sys
from typing import Any, Sequence


DEFAULT_DB = "~/.taskmem/memory.sqlite3"


def add_store_options(parser: argparse.ArgumentParser) -> None:
    """Share the same configuration convention with the stdio server."""
    parser.add_argument(
        "--db", default=os.environ.get("TASKMEM_DB", DEFAULT_DB), metavar="PATH",
        help="SQLite path (TASKMEM_DB; default: ~/.taskmem/memory.sqlite3)",
    )
    parser.add_argument(
        "--namespace", default=os.environ.get("TASKMEM_NAMESPACE", "default"),
        help="Memory scope (TASKMEM_NAMESPACE; default: default)",
    )
    parser.add_argument("--profile-owner", default=os.environ.get("TASKMEM_PROFILE_OWNER"),
                        help="Shared user profile in this database (default: the evidence namespace)")


def add_create_option(parser: argparse.ArgumentParser) -> None:
    parser.add_argument(
        "--no-create", action="store_true",
        help="Fail when the database file is missing instead of creating it",
    )


def resolve_db(db: str) -> str:
    return str(Path(db).expanduser().resolve())


def _positive_int(value: str) -> int:
    try:
        number = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("must be an integer") from exc
    if number <= 0:
        raise argparse.ArgumentTypeError("must be greater than zero")
    return number


def _sequence_number(value: str) -> int:
    try:
        number = int(value.removeprefix("#"))
    except ValueError as exc:
        raise argparse.ArgumentTypeError("must be an integer") from exc
    if number < 0:
        raise argparse.ArgumentTypeError("must be a zero-based, nonnegative sequence number")
    return number


def _budget_chars(value: str) -> int:
    try:
        number = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("must be an integer") from exc
    if not 0 <= number <= 100000:
        raise argparse.ArgumentTypeError("character budget must be between 0 and 100000")
    return number


def _revision_number(value: str) -> int:
    try:
        number = int(value)
    except ValueError as exc:
        raise argparse.ArgumentTypeError("must be an integer") from exc
    if number < -1:
        raise argparse.ArgumentTypeError("revision must be -1 (empty history) or a nonnegative source sequence")
    return number


def _evidence_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--revision", type=_revision_number,
                        help="Source sequence to inspect; default pins current state; -1 means empty history")
    parser.add_argument("--max-reads", type=_sequence_number, default=64,
                        help="Maximum distinct authoritative key probes, 0-128 (default: 64); not an I/O or token cap")


def _event_time(value: str) -> float:
    """Accept Unix seconds or ISO-8601 with an explicit timezone."""
    try:
        timestamp = float(value)
    except ValueError:
        try:
            parsed = datetime.fromisoformat(value.strip().replace("Z", "+00:00"))
        except ValueError as exc:
            raise argparse.ArgumentTypeError(
                "use Unix seconds or ISO-8601 with a timezone, e.g. 2026-11-15T12:00:00Z"
            ) from exc
        if parsed.tzinfo is None:
            raise argparse.ArgumentTypeError("ISO-8601 event time must include a timezone")
        timestamp = parsed.timestamp()
    if not math.isfinite(timestamp):
        raise argparse.ArgumentTypeError("event time must be finite")
    return timestamp


def _payload_options(parser: argparse.ArgumentParser, name: str = "text") -> None:
    parser.add_argument(name, nargs="?", help="Text; alternatively read a UTF-8 file or stdin")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--file", metavar="PATH", help="Read text from a UTF-8 file; '-' means stdin")
    group.add_argument("--stdin", action="store_true", help="Read text from standard input")


def _note_options(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--source", help="Provenance such as a file, URL, or task identifier")
    parser.add_argument("--tag", action="append", dest="tags", help="Tag; may be repeated")
    parser.add_argument("--pin", action="store_true", help="Prioritize this event in startup context")
    parser.add_argument("--event-time", type=_event_time, help="Unix seconds or timezone-aware ISO-8601")
    parser.add_argument("--idempotency-key", help="Stable event key to deduplicate retried/shared writes")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="taskmem",
        description="Local source-preserving memory. Options --db/--namespace precede the command.",
    )
    add_store_options(parser)
    add_create_option(parser)
    # Report the code being executed even when a source checkout shadows an
    # older distribution's metadata elsewhere on sys.path.
    from . import __version__
    parser.add_argument("--version", action="version", version=f"TaskMem {__version__}")
    commands = parser.add_subparsers(dest="command", required=True)

    lookup = commands.add_parser("read-fact", help="Check one exact current fact key in the selected namespace")
    lookup.add_argument("key")
    lookup.add_argument("--budget-chars", default=8000, type=_budget_chars)
    theory = commands.add_parser("theory", help="Evaluate finite instances of the v0.8 memory theory")
    theory.add_argument("family", help="Use catalog for operations and examples")
    theory.add_argument("operation", nargs="?")
    _payload_options(theory, "arguments")
    formal = commands.add_parser("export-theory", help="Export the complete pinned Lean proof project")
    formal.add_argument("directory")
    models = commands.add_parser("model-list", help="List the named streams in this namespace")
    models.add_argument("--after", default="")
    models.add_argument("--limit", type=_positive_int, default=16)
    model = commands.add_parser("model-create", help="Initialize a register, machine portfolio or finite temporal realization")
    model.add_argument("name")
    model.add_argument("family", choices=("register", "machine", "temporal"))
    _payload_options(model, "specification")
    advance = commands.add_parser("model-advance", help="Apply one event to a named model")
    advance.add_argument("name")
    advance.add_argument("expected_version", type=_sequence_number)
    _payload_options(advance, "event")
    batch = commands.add_parser("model-advance-batch", help="Apply a batch of events to a named model")
    batch.add_argument("name")
    batch.add_argument("expected_version", type=_sequence_number)
    _payload_options(batch, "events")
    read_model = commands.add_parser("model-read", help="Read a temporal statistic, inspect a model, or decode an age or candidate")
    read_model.add_argument("name")
    read_model.add_argument("query", type=_sequence_number, nargs="?")
    commands.add_parser("build-register", help="Build the optional pinned Lean packed-register engine")
    commands.add_parser("build-metric", help="Build the optional C metric candidate filter in the user cache")
    commands.add_parser("build-profile", help="Build the optional pinned Lean engine in the user cache")
    profile = commands.add_parser("profile", help="Read effective instructions for one repository")
    profile.add_argument("repository")
    interpret = commands.add_parser("interpret", help="Interpret one attributed turn with the scoped Lean engine")
    interpret.add_argument("--repository", required=True, help="Canonical active repository ID")
    _payload_options(interpret)
    interpret.add_argument("--conversation", required=True, help="Stable conversation ID for clarification replies")
    interpret.add_argument("--turn-id", required=True, help="Stable ID for this turn and its retries")
    interpret.add_argument("--direct", action="store_true", help="Input is an original direct user instruction")
    interpret.add_argument("--known", action="append", help="Known repository ID; repeat for additional repositories")
    interpret.add_argument("--change", help="Active change ID in this repository")
    interpret.add_argument("--style", action="append", dest="styles", help="Additional style phrase")
    interpret.add_argument("--check", action="append", dest="checks", help="Additional review-check phrase")

    note = commands.add_parser("note", help="Append a source event")
    _payload_options(note)
    _note_options(note)
    note.add_argument("--kind", default="note", help="Event kind accepted by the store (default: note)")
    note.add_argument("--key", help="Stable key; required when kind is fact")

    fact = commands.add_parser("fact", help="Write/revise a keyed fact while retaining prior versions")
    fact.add_argument("key", help="Stable fact key, e.g. project.database")
    _payload_options(fact)
    _note_options(fact)

    lookup = commands.add_parser("lookup", help="Read exact keyed values together at one source revision")
    lookup.add_argument("keys", nargs="*", help="Fact keys; an absent recorded key returns null")
    _evidence_options(lookup)

    verify = commands.add_parser("verify", help="Verify a conjunction of exact keyed claims at one revision")
    _payload_options(verify, "claims")
    _evidence_options(verify)
    verify.epilog = 'Claims JSON: [{"key":"project.database","equals":"SQLite"}, {"key":"deploy.ready","exists":true}]. Values compare exact text; unresolved is not false.'

    recall = commands.add_parser("recall", help="Retrieve evidence for a query")
    _payload_options(recall, "query")
    original = commands.add_parser("read-task-source", help="Expand a completed message from an attached task")
    original.add_argument("thread_id")
    original.add_argument("item_id")
    original.add_argument("--offset", type=_sequence_number, default=0)
    original.add_argument("--budget-chars", type=_positive_int, default=4000)
    status_cmd = commands.add_parser("task-status", help="Read the latest checked report or recent progress")
    status_cmd.add_argument("thread_id")
    status_cmd.add_argument("--query", default="status")
    status_cmd.add_argument("--limit", type=_positive_int, default=4)
    status_cmd.add_argument("--budget-chars", type=_budget_chars, default=2000)
    learn = commands.add_parser("learn-recall", help="Record the source that answered a recall query")
    _payload_options(learn, "query")
    learn.add_argument("--relevant-seq", type=_sequence_number, required=True)
    learn.add_argument("--observation-id", required=True, help="Unique key for this labelled demand and its retries")
    for command in (recall, learn):
        command.add_argument("--limit", type=_positive_int, default=8)
        command.add_argument("--budget-chars", type=_budget_chars, default=6000)
        command.add_argument("--include-superseded", action="store_true", help="Include explicitly labeled fact history")
    recall.add_argument("--mode", choices=("auto", "hybrid", "lexical", "metric", "bm25", "messages", "passages", "timeline"), default="auto")
    recall.add_argument("--text-only", action="store_true", help="Print only the budgeted context, without JSON metadata")

    wake = commands.add_parser("wake", help="Get budgeted startup context")
    wake.add_argument("--budget-chars", type=_budget_chars, default=8000)
    wake.add_argument("--query", help="Optional query to focus startup context")
    wake.add_argument("--repository", help="Include the effective scoped profile in the JSON result")
    wake.add_argument("--text-only", action="store_true", help="Print only the budgeted context")
    for command in (wake, learn, recall):
        command.add_argument("--demand-decay", default="1", help="Discount per observed recall label, e.g. 3/4 (default: uniform)")
        command.add_argument("--demand-context", choices=("unconditional", "previous_source"), default="unconditional",
                             help="Optionally condition on the most recent verified source")
    for command in (wake, recall):
        command.add_argument("--thread-id", help="Read original evidence from this attached lcode task")

    nap = commands.add_parser("nap", help="Offer pending summary tasks; does not generate or write summaries")
    nap.add_argument("--limit", type=_positive_int, default=1)

    merge = commands.add_parser("merge", help="Store an externally written summary for a ready dyadic interval")
    merge.add_argument("lo", type=_sequence_number)
    merge.add_argument("hi", type=_sequence_number)
    _payload_options(merge, "summary")
    merge.add_argument("--summary", dest="summary_option", help="Summary text; alternative to the positional summary")
    merge.add_argument("--expected-digest", help="Source digest from nap; prevents stale summary writes")

    zoom = commands.add_parser("zoom", help="Read a source event or expand a summarized interval")
    zoom.add_argument("lo", type=_sequence_number)
    zoom.add_argument("hi", nargs="?", type=_sequence_number)

    consolidate = commands.add_parser("consolidate", help="Build the local prototype index from a source snapshot")
    consolidate.add_argument("--k", "--clusters", dest="k", type=_positive_int, default=8)
    consolidate.add_argument("--seed", type=int, default=0)
    consolidate.add_argument("--epochs", type=_positive_int, default=3)

    commands.add_parser("stats", help="Inspect counts, index status, and limitations")
    commands.add_parser("usage", help="Count sources and MCP reads for every namespace in this database")
    commands.add_parser("export", help="Export this namespace's original events, including fact history, as JSON")
    commands.add_parser("init", help="Initialize the selected local database and namespace")
    commands.add_parser("codex-block", help="Print the optional AGENTS.md integration text; changes no files")
    commands.add_parser("mcp", help="Run the optional MCP stdio server (requires the [mcp] extra)")

    revise = commands.add_parser("revise", help="Replace one source event's text in place; the previous text is not kept")
    revise.add_argument("seq", type=_sequence_number, help="Source sequence number, e.g. 17 or '#17'")
    _payload_options(revise)

    redact = commands.add_parser("redact", help="Overwrite one source event with a tombstone and drop derived views")
    redact.add_argument("seq", type=_sequence_number, help="Source sequence number, e.g. 17 or '#17'")

    commands.add_parser("scrub", help="Retry the storage rewrite after a revise or redact reported it incomplete")

    forget = commands.add_parser("forget-summary", help="Invalidate a cached summary and its ancestors; keep source events")
    forget.add_argument("lo", type=_sequence_number)
    forget.add_argument("hi", type=_sequence_number)
    return parser


def _read_payload(args: argparse.Namespace, name: str = "text") -> str:
    inline = getattr(args, name, None)
    option = getattr(args, f"{name}_option", None)
    file_name = getattr(args, "file", None)
    from_stdin = bool(getattr(args, "stdin", False))
    supplied = int(inline is not None) + int(option is not None) + int(file_name is not None) + int(from_stdin)
    if supplied > 1:
        alias = f", --{name}" if hasattr(args, f"{name}_option") else ""
        raise ValueError(f"supply {name} once: positional text{alias}, --file, or --stdin")
    if option is not None:
        inline = option
    if inline is not None:
        result = inline
    elif file_name is not None and file_name != "-":
        result = Path(file_name).expanduser().read_text(encoding="utf-8")
    elif from_stdin or file_name == "-" or not sys.stdin.isatty():
        result = sys.stdin.read()
    else:
        raise ValueError(f"{name} is required; use positional text, --file PATH, or --stdin")
    if not result.strip():
        raise ValueError(f"{name} must not be empty")
    return result


def codex_instructions() -> str:
    return resources.files("taskmem").joinpath("codex_instructions.md").read_text(encoding="utf-8")


def _run(args: argparse.Namespace) -> Any:
    # Lazy import keeps --help and codex-block usable independently of database startup.
    from .core import MemoryStore

    command = args.command
    if command in ("theory", "export-theory"):
        from . import theory
        if command == "export-theory":
            return theory.export_project(args.directory)
        if args.family == "catalog":
            return theory.catalog()
        return theory.run(args.family, args.operation, json.loads(_read_payload(args, "arguments")))
    payload = None
    if command in ("note", "fact", "revise", "interpret"):
        payload = _read_payload(args)
    elif command == "merge":
        payload = _read_payload(args, "summary")
    elif command == "verify":
        payload = json.loads(_read_payload(args, "claims"))
    elif command in ("recall", "learn-recall"):
        payload = _read_payload(args, "query")
        if command != "recall" or args.mode != "timeline":
            payload = payload.strip()
    if command == "init" and args.no_create:
        raise ValueError("init creates the database; do not combine it with --no-create")
    if command == "build-register":
        from .bounded_engine import build
        return {"executable": str(build())}
    if command == "build-metric":
        from .native_build import build_metric
        return {"library": str(build_metric())}
    if command == "build-profile":
        from .scoped import build_profile
        return {"executable": str(build_profile())}
    if command == "wake" and args.repository and args.text_only:
        raise ValueError("The repository profile is structured. Use JSON output with --repository.")

    db = resolve_db(args.db)
    with MemoryStore(db, namespace=args.namespace, create=not args.no_create, profile_owner=args.profile_owner) as store:
        if command == "read-task-source":
            from .conversation import task_source
            return task_source(store, args.thread_id, args.item_id, args.offset, args.budget_chars)
        if command == "task-status":
            from .conversation import retrieve
            return retrieve(store, args.query, args.limit, args.budget_chars, args.thread_id, task_status=True)
        if command == "read-fact":
            return store.read_fact(args.key, args.budget_chars)
        if command == "model-list":
            return store.model_list(args.limit, args.after)
        if command == "model-create":
            return store.model_create(args.name, args.family, json.loads(_read_payload(args, "specification")))
        if command == "model-advance":
            return store.model_advance(args.name, args.expected_version, json.loads(_read_payload(args, "event")))
        if command == "model-advance-batch":
            return store.model_advance_batch(args.name, args.expected_version, json.loads(_read_payload(args, "events")))
        if command == "model-read":
            return store.model_read(args.name, args.query)
        if command == "profile":
            return store.profile(args.repository)
        if command == "interpret":
            return store.interpret(payload, args.repository, args.conversation, args.turn_id,
                                   source="direct" if args.direct else "reported", known=args.known,
                                   change=args.change, styles=args.styles, checks=args.checks)
        if command in ("note", "fact"):
            return store.note(
                payload, kind="fact" if command == "fact" else args.kind,
                key=args.key, source=args.source, tags=args.tags, pin=args.pin,
                event_time=args.event_time, idempotency_key=args.idempotency_key,
            )
        if command == "lookup":
            return store.lookup(args.keys, max_reads=args.max_reads, revision=args.revision)
        if command == "verify":
            return store.verify(payload, max_reads=args.max_reads, revision=args.revision)
        if command == "learn-recall":
            return store.learn_recall(payload, args.relevant_seq, args.observation_id, args.limit,
                                      args.budget_chars, args.include_superseded, args.demand_decay, args.demand_context)
        if command == "recall":
            return store.recall(
                payload, limit=args.limit, budget_chars=args.budget_chars,
                mode=args.mode, include_superseded=args.include_superseded, demand_decay=args.demand_decay,
                demand_context=args.demand_context, thread_id=args.thread_id,
            )
        if command == "wake":
            return store.wake(budget_chars=args.budget_chars, query=args.query, repository=args.repository,
                              demand_decay=args.demand_decay, demand_context=args.demand_context, thread_id=args.thread_id)
        if command == "nap":
            return store.nap(limit=args.limit)
        if command == "merge":
            return store.merge(args.lo, args.hi, payload, expected_digest=args.expected_digest)
        if command == "zoom":
            return store.zoom(args.lo, args.hi)
        if command == "consolidate":
            return store.consolidate(k=args.k, seed=args.seed, epochs=args.epochs)
        if command == "stats":
            return store.stats()
        if command == "usage":
            return store.usage()
        if command == "export":
            return store.export()
        if command == "init":
            return {"initialized": True, "db": db, "namespace": args.namespace, "stats": store.stats()}
        if command == "forget-summary":
            return store.forget_summary(args.lo, args.hi)
        if command == "revise":
            return store.revise(args.seq, payload)
        if command == "redact":
            return store.redact(args.seq)
        if command == "scrub":
            return store.scrub()
    raise ValueError(f"unknown command: {command}")


def main(argv: Sequence[str] | None = None) -> int:
    args = build_parser().parse_args(argv)
    try:
        if args.command == "mcp":
            from .mcp_server import main as mcp_main

            options = ["--db", args.db, "--namespace", args.namespace]
            if args.profile_owner is not None:
                options.extend(["--profile-owner", args.profile_owner])
            return mcp_main(options)
        if args.command == "codex-block":
            sys.stdout.write(codex_instructions())
            return 0
        result = _run(args)
        if getattr(args, "text_only", False):
            sys.stdout.write(result["text"])
        else:
            print(json.dumps(result, ensure_ascii=False, indent=2, allow_nan=False))
        return 0
    except BrokenPipeError:
        return 0
    except KeyboardInterrupt:
        return 130
    except (ValueError, OSError, sqlite3.Error) as exc:
        print(json.dumps({"error": str(exc), "type": type(exc).__name__}, ensure_ascii=False), file=sys.stderr)
        return 2 if isinstance(exc, ValueError) else 1


if __name__ == "__main__":
    raise SystemExit(main())
