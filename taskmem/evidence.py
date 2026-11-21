"""Restricted, revision-consistent queries over recorded keyed facts.

The authority is the available event prefix selected by a namespace revision.
These functions do not interpret natural language or establish external truth.
They expose a logical key-probe budget, not a physical I/O or running-time bound.
"""
from __future__ import annotations

from typing import TYPE_CHECKING, Any

from .evidence_planning import run as run

if TYPE_CHECKING:
    from .core import MemoryStore

MAX_QUERY_ITEMS = 128
MAX_READS = 128
CONTRACT = {
    "name": "taskmem.keyed-facts.v1",
    "semantics": "Closed-world recorded keyed facts; exact case-sensitive text equality.",
    "revision_semantics": "Namespace admission sequence plus destructive fact edits; affected historical pins expire.",
    "scope": "Stored claims only; no semantic interpretation or external-world truth guarantee.",
}
READ_MODEL = (
    "One logical authoritative key probe per distinct inspected key, including absence; "
    "repeated-key claims reuse the result. Excludes revision metadata, initialization, "
    "index construction, returned bytes, physical I/O, and CPU time."
)


def _key(value: Any) -> str:
    if not isinstance(value, str) or not value.strip() or len(value) > 500 or "\x00" in value:
        raise ValueError("Each key must be nonempty text up to 500 characters, without NUL")
    return value


def _options(max_reads: Any, revision: Any) -> None:
    if isinstance(max_reads, bool) or not isinstance(max_reads, int) or not 0 <= max_reads <= MAX_READS:
        raise ValueError(f"max_reads must be an integer between 0 and {MAX_READS}")
    if revision is not None and (
        isinstance(revision, bool) or not isinstance(revision, int) or not -1 <= revision <= 2**63 - 1
    ):
        raise ValueError("revision must be null or an integer between -1 and 2**63-1")


def _keys(keys: Any) -> list[str]:
    if not isinstance(keys, list) or len(keys) > MAX_QUERY_ITEMS:
        raise ValueError(f"keys must be a list of at most {MAX_QUERY_ITEMS} strings")
    # Preserve the caller's declared probe order while charging duplicates once.
    return list(dict.fromkeys(_key(key) for key in keys))


def _claims(claims: Any) -> list[dict[str, Any]]:
    if not isinstance(claims, list) or len(claims) > MAX_QUERY_ITEMS:
        raise ValueError(f"claims must be a list of at most {MAX_QUERY_ITEMS} objects")
    result = []
    for claim in claims:
        if not isinstance(claim, dict) or set(claim) not in ({"key", "equals"}, {"key", "exists"}):
            raise ValueError("Each claim must contain exactly key and either equals or exists")
        key = _key(claim["key"])
        if "equals" in claim:
            value = claim["equals"]
            # Empty text is a valid comparison even though admitted fact text is nonempty.
            if not isinstance(value, str) or len(value) > 64_000 or "\x00" in value:
                raise ValueError("equals must be text up to 64000 characters, without NUL")
            result.append({"key": key, "equals": value})
        else:
            if not isinstance(claim["exists"], bool):
                raise ValueError("exists must be a boolean")
            result.append({"key": key, "exists": claim["exists"]})
    return result


def _probe(store: MemoryStore, key: str, revision: int) -> dict[str, Any]:
    """One complete keyed lookup; caller must hold the query's read transaction."""
    row = store.conn.execute(
        """SELECT e.id,e.seq,e.text,e.source FROM events e
           WHERE e.namespace=? AND e.kind='fact' AND e.fact_key=? AND e.seq<=?
             AND NOT EXISTS (SELECT 1 FROM events n WHERE n.namespace=e.namespace AND n.supersedes=e.id AND n.seq<=?)
           ORDER BY e.seq DESC LIMIT 1""",
        (store.namespace, key, revision, revision),
    ).fetchone()
    return {
        "key": key,
        "exists": row is not None,
        "value": row["text"] if row is not None else None,
        "source_id": row["id"] if row is not None else None,
        "source_seq": row["seq"] if row is not None else None,
        "source": row["source"] if row is not None else None,
        "certificate": "latest_fact_at_revision" if row is not None else "no_fact_at_revision",
    }


def _base(store: MemoryStore, revision: int | None, max_reads: int) -> dict[str, Any]:
    # This SELECT establishes the SQLite snapshot before any authoritative probes.
    edits = store.conn.execute("SELECT edit_count FROM fact_edits WHERE namespace=? ORDER BY revision DESC LIMIT 1",
                               (store.namespace,)).fetchone()
    latest = store._revision() + (edits[0] if edits else 0)
    chosen = latest if revision is None else revision
    if chosen > latest:
        raise ValueError("revision is newer than the source revision in this namespace")
    prior = store.conn.execute("SELECT edit_count FROM fact_edits WHERE namespace=? AND revision<=? "
                               "ORDER BY revision DESC LIMIT 1", (store.namespace, chosen)).fetchone()
    limit = chosen - (prior[0] if prior else 0)
    invalidated = store.conn.execute("SELECT 1 FROM fact_edits WHERE namespace=? AND revision>? AND source_seq<=? LIMIT 1",
                                     (store.namespace, chosen, limit)).fetchone()
    if invalidated:
        raise ValueError("revision invalidated by in-place fact edit; request the current revision")
    return {
        "source_seq_limit": limit,
        "namespace": store.namespace,
        "revision": chosen,
        "latest_revision": latest,
        "max_reads": max_reads,
        "reads_used": 0,
        "contract": dict(CONTRACT),
        "read_model": READ_MODEL,
    }


def lookup(store: MemoryStore, keys: list[str], max_reads: int = 64,
           revision: int | None = None) -> dict[str, Any]:
    """Read declared keys from one revision, with explicit partial-result status.

    A missing key is resolved as absent under recorded-key semantics. In contrast,
    an unread key is unresolved; it is never reported as absent. The returned
    answer is null unless every requested distinct key has been inspected.
    """
    requested = _keys(keys)
    _options(max_reads, revision)
    with store._transaction():
        result = _base(store, revision, max_reads)
        evidence = [_probe(store, key, result["source_seq_limit"]) for key in requested[:max_reads]]
        unresolved = requested[len(evidence):]
        result.update(
            status="partial" if unresolved else "complete",
            answer=None if unresolved else {item["key"]: item["value"] for item in evidence},
            reads_used=len(evidence),
            evidence=evidence,
            unresolved_keys=unresolved,
            reason="budget_exhausted" if unresolved else "complete_lookup",
        )
        return result


def verify(store: MemoryStore, claims: list[dict[str, Any]], max_reads: int = 64,
           revision: int | None = None) -> dict[str, Any]:
    """Verify a grounded conjunction of exact-value or existence claims.

    All distinct keys are read at one revision. A false literal certifies false
    for the whole conjunction; true requires all literals. Insufficient budget
    produces an unresolved answer. Empty conjunctions are true without probes.
    """
    requested = _claims(claims)
    _options(max_reads, revision)
    with store._transaction():
        result = _base(store, revision, max_reads)
        seen: dict[str, dict[str, Any]] = {}
        checks = []
        answer: bool | None = True
        reason = "all_claims_verified"
        for index, claim in enumerate(requested):
            key = claim["key"]
            if key not in seen:
                if len(seen) == max_reads:
                    answer = None
                    reason = "budget_exhausted"
                    break
                seen[key] = _probe(store, key, result["source_seq_limit"])
            item = seen[key]
            if "equals" in claim:
                matched = item["exists"] and item["value"] == claim["equals"]
            else:
                matched = item["exists"] == claim["exists"]
            checks.append({"claim_index": index, "claim": claim, "matched": matched})
            if not matched:
                answer = False
                reason = "counterexample"
                break
        unchecked = list(range(len(checks), len(requested)))
        result.update(
            status="unresolved" if answer is None else "verified",
            answer=answer,
            reads_used=len(seen),
            evidence=list(seen.values()),
            checks=checks,
            unchecked_claim_indices=unchecked,
            unresolved_keys=list(dict.fromkeys(requested[i]["key"] for i in unchecked
                                               if requested[i]["key"] not in seen)) if answer is None else [],
            reason=reason,
        )
        return result
