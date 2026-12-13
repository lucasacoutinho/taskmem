//! Live coordination storage: fenced TTL leases and the admitted-event change cursor.
//!
//! Leases are ephemeral. They live in their own table, outside FTS, summaries, wake and the
//! logical archive. Every mutation runs in one writer transaction and applies a decision from
//! `taskmem_core::coordination`.
use super::{
    events::{self, Checked, Note, namespace_state},
    schema,
};
use crate::domain::{
    StoreError, StoreResult,
    evidence::{EventKind, validate_text},
};
use rusqlite::{Connection, OptionalExtension, Transaction, params};
use serde::Serialize;
use serde_json::{Value, json};
use taskmem_core::coordination::{
    AcquireDecision, FenceDecision, LeaseSlot, deadline, decide_acquire, decide_release,
    decide_renew,
};

pub const MAX_TTL_MS: u64 = 86_400_000;
pub const MAX_METADATA_BYTES: usize = 4_096;
pub const MAX_CHANGES: usize = 128;
pub const MAX_LEASES: usize = 128;

/// One stored lease row.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct Lease {
    pub scope: String,
    pub holder: String,
    pub epoch: u64,
    pub acquired_at_ms: i64,
    pub expires_at_ms: i64,
    pub expired: bool,
    pub metadata: Option<Value>,
}

/// The outcome of an acquire. `lease` is the caller's lease when `acquired`, and the
/// current holder's lease otherwise.
#[derive(Debug, Clone, PartialEq, Serialize)]
pub struct Acquired {
    pub acquired: bool,
    pub extended: bool,
    pub reclaimed_from: Option<String>,
    pub lease: Lease,
}

/// A lease scope and the epoch it was released at.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Released {
    pub scope: String,
    pub epoch: u64,
}

pub fn validate_scope(scope: &str) -> StoreResult<()> {
    validate_text(scope, "scope", 500)?;
    if scope.is_empty() {
        return Err(StoreError::invalid("scope must not be empty"));
    }
    Ok(())
}

pub fn validate_holder(holder: &str) -> StoreResult<()> {
    validate_text(holder, "holder", 200)?;
    if holder.is_empty() {
        return Err(StoreError::invalid("holder must not be empty"));
    }
    Ok(())
}

/// Converts a TTL in seconds to milliseconds, within (0, 86400] seconds.
pub fn ttl_ms(ttl_secs: f64) -> StoreResult<u64> {
    let ms = (ttl_secs * 1000.0).round();
    if !ttl_secs.is_finite() || ms < 1.0 || ms > MAX_TTL_MS as f64 {
        return Err(StoreError::invalid(
            "ttl_secs must be greater than 0 and at most 86400",
        ));
    }
    Ok(ms as u64)
}

/// Converts the store clock in seconds to whole milliseconds.
pub fn clock_ms(now: f64) -> StoreResult<u64> {
    let ms = (now * 1000.0).floor();
    if !now.is_finite() || ms < 0.0 || ms >= i64::MAX as f64 {
        return Err(StoreError::invalid("non-finite timestamp"));
    }
    Ok(ms as u64)
}

fn metadata_text(metadata: Option<&Value>) -> StoreResult<Option<String>> {
    let Some(value) = metadata else {
        return Ok(None);
    };
    if !value.is_object() {
        return Err(StoreError::invalid("metadata must be a JSON object"));
    }
    let text = serde_json::to_string(value)?;
    if text.len() > MAX_METADATA_BYTES {
        return Err(StoreError::invalid("metadata must be at most 4096 bytes"));
    }
    Ok(Some(text))
}

fn signed(v: u64) -> StoreResult<i64> {
    i64::try_from(v).map_err(|_| StoreError::record("lease value out of range"))
}

fn unsigned(v: i64) -> StoreResult<u64> {
    u64::try_from(v).map_err(|_| StoreError::record("negative lease value"))
}

struct Row {
    holder: Option<String>,
    epoch: u64,
    acquired_at_ms: Option<i64>,
    expires_at_ms: Option<i64>,
    metadata: Option<String>,
}

impl Row {
    fn slot(&self, caller: &str) -> StoreResult<LeaseSlot> {
        Ok(match (&self.holder, self.expires_at_ms) {
            (Some(holder), Some(expires)) => LeaseSlot::Held {
                epoch: self.epoch,
                by_caller: holder == caller,
                expires_at_ms: unsigned(expires)?,
            },
            _ => LeaseSlot::Released { epoch: self.epoch },
        })
    }

    fn lease(self, scope: &str, now_ms: u64) -> StoreResult<Option<Lease>> {
        let (Some(holder), Some(acquired_at_ms), Some(expires_at_ms)) =
            (self.holder, self.acquired_at_ms, self.expires_at_ms)
        else {
            return Ok(None);
        };
        Ok(Some(Lease {
            scope: scope.to_owned(),
            holder,
            epoch: self.epoch,
            acquired_at_ms,
            expires_at_ms,
            expired: unsigned(expires_at_ms)? <= now_ms,
            metadata: self
                .metadata
                .as_deref()
                .map(serde_json::from_str)
                .transpose()?,
        }))
    }
}

const ROW: &str = "SELECT holder, epoch, acquired_at_ms, expires_at_ms, metadata
    FROM coordination_leases
    WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND scope=?";

fn row(c: &Connection, ns: &str, scope: &str) -> StoreResult<Option<Row>> {
    if !schema::has_coordination(c)? {
        return Ok(None);
    }
    c.query_row(ROW, params![ns, scope], |r| {
        Ok((
            r.get(0)?,
            r.get::<_, i64>(1)?,
            r.get(2)?,
            r.get(3)?,
            r.get(4)?,
        ))
    })
    .optional()?
    .map(|(holder, epoch, acquired_at_ms, expires_at_ms, metadata)| {
        Ok(Row {
            holder,
            epoch: unsigned(epoch)?,
            acquired_at_ms,
            expires_at_ms,
            metadata,
        })
    })
    .transpose()
}

fn current(c: &Connection, ns: &str, scope: &str, now_ms: u64) -> StoreResult<Option<Lease>> {
    row(c, ns, scope)?.map_or(Ok(None), |r| r.lease(scope, now_ms))
}

/// Acquires `scope` for `holder`. A live lease of another holder leaves the scope unchanged and
/// reports that holder. An expired lease is reclaimed with the next fencing epoch. The caller's
/// own live lease keeps its epoch and moves its expiry.
pub fn acquire(
    conn: &mut Connection,
    ns: &str,
    scope: &str,
    holder: &str,
    ttl_ms: u64,
    metadata: Option<&Value>,
    now_ms: u64,
) -> StoreResult<Acquired> {
    crate::domain::Namespace::parse(ns)?;
    validate_scope(scope)?;
    validate_holder(holder)?;
    let metadata = metadata_text(metadata)?;
    let expires = deadline(now_ms, ttl_ms)
        .and_then(|t| i64::try_from(t).ok())
        .ok_or_else(|| StoreError::invalid("lease deadline out of range"))?;
    let tx = crate::storage::io::sqlite::writer(conn)?;
    let prior = row(&tx, ns, scope)?;
    let slot = prior
        .as_ref()
        .map_or(Ok(LeaseSlot::Vacant), |r| r.slot(holder))?;
    let (epoch, extended) = match decide_acquire(slot, now_ms) {
        AcquireDecision::Busy { .. } => {
            let lease = prior
                .and_then(|r| r.lease(scope, now_ms).transpose())
                .ok_or_else(|| StoreError::internal("busy lease has no holder"))??;
            return Ok(Acquired {
                acquired: false,
                extended: false,
                reclaimed_from: None,
                lease,
            });
        }
        AcquireDecision::Exhausted => {
            return Err(StoreError::record("lease epoch exhausted"));
        }
        AcquireDecision::Granted { epoch } => (epoch, false),
        AcquireDecision::Extended { epoch } => (epoch, true),
    };
    let reclaimed_from = match (slot, &prior) {
        (LeaseSlot::Held { .. }, Some(r)) if !extended => r.holder.clone(),
        _ => None,
    };
    schema::ensure_coordination(&tx)?;
    schema::intern(&tx, ns)?;
    let acquired_at = if extended {
        prior
            .as_ref()
            .and_then(|r| r.acquired_at_ms)
            .ok_or_else(|| StoreError::internal("extended lease has no grant time"))?
    } else {
        signed(now_ms)?
    };
    let metadata = if extended && metadata.is_none() {
        prior.and_then(|r| r.metadata)
    } else {
        metadata
    };
    tx.execute(
        "INSERT INTO coordination_leases(namespace_id, scope, holder, epoch, acquired_at_ms, expires_at_ms, metadata)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?, ?, ?, ?, ?)
        ON CONFLICT(namespace_id, scope) DO UPDATE SET holder=excluded.holder, epoch=excluded.epoch,
        acquired_at_ms=excluded.acquired_at_ms, expires_at_ms=excluded.expires_at_ms,
        metadata=excluded.metadata",
        params![ns, scope, holder, signed(epoch)?, acquired_at, expires, metadata],
    )?;
    let lease = current(&tx, ns, scope, now_ms)?
        .ok_or_else(|| StoreError::internal("granted lease is missing"))?;
    tx.commit()?;
    Ok(Acquired {
        acquired: true,
        extended,
        reclaimed_from,
        lease,
    })
}

fn fenced(kind: &str, scope: &str, presented: u64, current: Option<Lease>) -> StoreError {
    let message = match kind {
        "lease_expired" => "lease expired",
        _ => "lease is not held at this epoch",
    };
    StoreError::conflict(message).with_detail(json!({
        "type": kind,
        "scope": scope,
        "epoch": presented,
        "current": current,
    }))
}

/// Extends the caller's live lease at `epoch` to `now_ms + ttl_ms`.
pub fn renew(
    conn: &mut Connection,
    ns: &str,
    scope: &str,
    holder: &str,
    epoch: u64,
    ttl_ms: u64,
    now_ms: u64,
) -> StoreResult<Lease> {
    crate::domain::Namespace::parse(ns)?;
    validate_scope(scope)?;
    validate_holder(holder)?;
    let expires = deadline(now_ms, ttl_ms)
        .and_then(|t| i64::try_from(t).ok())
        .ok_or_else(|| StoreError::invalid("lease deadline out of range"))?;
    let tx = crate::storage::io::sqlite::writer(conn)?;
    let slot = row(&tx, ns, scope)?.map_or(Ok(LeaseSlot::Vacant), |r| r.slot(holder))?;
    match decide_renew(slot, epoch, now_ms) {
        FenceDecision::Accepted => {}
        FenceDecision::Expired { .. } => {
            return Err(fenced(
                "lease_expired",
                scope,
                epoch,
                current(&tx, ns, scope, now_ms)?,
            ));
        }
        FenceDecision::Fenced { .. } => {
            return Err(fenced(
                "lease_fenced",
                scope,
                epoch,
                current(&tx, ns, scope, now_ms)?,
            ));
        }
    }
    tx.execute(
        "UPDATE coordination_leases SET expires_at_ms=?
        WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND scope=?",
        params![expires, ns, scope],
    )?;
    let lease = current(&tx, ns, scope, now_ms)?
        .ok_or_else(|| StoreError::internal("renewed lease is missing"))?;
    tx.commit()?;
    Ok(lease)
}

/// Releases the caller's lease at `epoch`. Returns `false` when that epoch was already released,
/// so a retried release succeeds.
pub fn release(
    conn: &mut Connection,
    ns: &str,
    scope: &str,
    holder: &str,
    epoch: u64,
    now_ms: u64,
) -> StoreResult<bool> {
    crate::domain::Namespace::parse(ns)?;
    validate_scope(scope)?;
    validate_holder(holder)?;
    let tx = crate::storage::io::sqlite::writer(conn)?;
    let slot = row(&tx, ns, scope)?.map_or(Ok(LeaseSlot::Vacant), |r| r.slot(holder))?;
    if slot == (LeaseSlot::Released { epoch }) {
        return Ok(false);
    }
    if let FenceDecision::Fenced { .. } | FenceDecision::Expired { .. } =
        decide_release(slot, epoch)
    {
        return Err(fenced(
            "lease_fenced",
            scope,
            epoch,
            current(&tx, ns, scope, now_ms)?,
        ));
    }
    tx.execute(
        "UPDATE coordination_leases SET holder=NULL, acquired_at_ms=NULL, expires_at_ms=NULL, metadata=NULL
        WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND scope=?",
        params![ns, scope],
    )?;
    tx.commit()?;
    Ok(true)
}

fn release_holder(tx: &Transaction, ns: &str, holder: &str) -> StoreResult<Vec<Released>> {
    if !schema::has_coordination(tx)? {
        return Ok(vec![]);
    }
    let mut stmt = tx.prepare(
        "UPDATE coordination_leases SET holder=NULL, acquired_at_ms=NULL, expires_at_ms=NULL, metadata=NULL
        WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND holder=?
        RETURNING scope, epoch",
    )?;
    let mut released = stmt
        .query_map(params![ns, holder], |r| {
            Ok((r.get::<_, String>(0)?, r.get::<_, i64>(1)?))
        })?
        .map(|r| {
            let (scope, epoch) = r?;
            Ok(Released {
                scope,
                epoch: unsigned(epoch)?,
            })
        })
        .collect::<StoreResult<Vec<_>>>()?;
    released.sort_by(|a, b| a.scope.cmp(&b.scope));
    Ok(released)
}

/// The outcome of a drop: every lease the holder had, and the handoff note if one was written.
#[derive(Debug, Clone)]
pub struct Dropped {
    pub released: Vec<Released>,
    pub handoff: Option<events::Admission>,
}

/// Releases every lease `holder` has in the namespace and, when `handoff` is given, admits it in
/// the same transaction. Either both happen or neither does.
pub fn drop_holder(
    conn: &mut Connection,
    ns: &str,
    holder: &str,
    handoff: Option<&Note>,
    now: f64,
) -> StoreResult<Dropped> {
    crate::domain::Namespace::parse(ns)?;
    validate_holder(holder)?;
    let checked = handoff
        .map(|note| {
            if note.kind != EventKind::Note {
                return Err(StoreError::invalid("handoff must be a note"));
            }
            Checked::new(ns, note, None, now)
        })
        .transpose()?;
    let tx = crate::storage::io::sqlite::writer(conn)?;
    let released = release_holder(&tx, ns, holder)?;
    let handoff = match (handoff, &checked) {
        (Some(note), Some(checked)) => Some(events::admit_in(&tx, ns, note, checked)?),
        _ => None,
    };
    tx.commit()?;
    Ok(Dropped { released, handoff })
}

/// Lists leases in the namespace, optionally for one scope or holder. Expired leases that no
/// acquire has reclaimed yet are listed with `expired: true` when `include_expired` is set.
pub fn leases(
    c: &Connection,
    ns: &str,
    scope: Option<&str>,
    holder: Option<&str>,
    include_expired: bool,
    now_ms: u64,
) -> StoreResult<Vec<Lease>> {
    crate::domain::Namespace::parse(ns)?;
    if let Some(s) = scope {
        validate_scope(s)?;
    }
    if let Some(h) = holder {
        validate_holder(h)?;
    }
    if !schema::has_coordination(c)? {
        return Ok(vec![]);
    }
    let mut stmt = c.prepare(
        "SELECT scope, holder, epoch, acquired_at_ms, expires_at_ms, metadata
        FROM coordination_leases
        WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND holder IS NOT NULL
        AND (?2 IS NULL OR scope=?2) AND (?3 IS NULL OR holder=?3)
        AND (?4 OR expires_at_ms>?5)
        ORDER BY scope LIMIT ?6",
    )?;
    let rows = stmt.query_map(
        params![
            ns,
            scope,
            holder,
            include_expired,
            signed(now_ms)?,
            MAX_LEASES as i64
        ],
        |r| {
            Ok((
                r.get::<_, String>(0)?,
                Row {
                    holder: r.get(1)?,
                    epoch: 0,
                    acquired_at_ms: r.get(3)?,
                    expires_at_ms: r.get(4)?,
                    metadata: r.get(5)?,
                },
                r.get::<_, i64>(2)?,
            ))
        },
    )?;
    let mut out = Vec::new();
    for r in rows {
        let (scope, mut row, epoch) = r?;
        row.epoch = unsigned(epoch)?;
        out.extend(row.lease(&scope, now_ms)?);
    }
    Ok(out)
}

/// Removes every lease row of the namespace. Used by namespace purge.
pub(crate) fn purge(tx: &Connection, ns: &str) -> StoreResult<()> {
    if schema::has_coordination(tx)? {
        tx.execute(
            "DELETE FROM coordination_leases WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
            [ns],
        )?;
    }
    Ok(())
}

/// A filter and page size for [`changes`].
#[derive(Debug, Clone)]
pub struct ChangeQuery {
    pub since_seq: i64,
    pub kinds: Vec<String>,
    pub keys: Vec<String>,
    pub limit: usize,
}

impl Default for ChangeQuery {
    fn default() -> Self {
        Self {
            since_seq: -1,
            kinds: vec![],
            keys: vec![],
            limit: 32,
        }
    }
}

/// One admitted event after the cursor, with metadata shaped like an MCP Events occurrence.
#[derive(Debug, Clone)]
pub struct Change {
    pub event: crate::domain::EventRecord,
    pub active: bool,
    pub timestamp: String,
}

impl Change {
    /// The event type: keyed facts and every other admitted event.
    pub fn name(&self) -> &'static str {
        if self.event.fact_key.is_some() {
            FACT_EVENT
        } else {
            NOTE_EVENT
        }
    }
}

pub const FACT_EVENT: &str = "taskmem.fact.admitted";
pub const NOTE_EVENT: &str = "taskmem.note.admitted";

/// A page of admitted events after `since_seq`.
#[derive(Debug, Clone)]
pub struct Changes {
    pub changes: Vec<Change>,
    /// The sequence to pass as the next `since_seq`.
    pub next_seq: i64,
    /// The namespace's admitted-event head.
    pub head_seq: i64,
    /// The evidence revision, which also counts in-place fact edits.
    pub revision: i64,
    /// Moves on every admission, revision and redaction.
    pub state_version: i64,
    pub has_more: bool,
    /// The cursor could not be honored: it is ahead of this namespace's head.
    pub truncated: bool,
}

/// Reads admitted events with `seq > since_seq` in sequence order from one snapshot. Sequences
/// start at 0, so `since_seq = -1` reads from the beginning.
///
/// Revisions and redactions do not allocate a sequence. A page shows each event in its current
/// state, and `state_version` moves when an earlier event changes in place.
pub fn changes(c: &mut Connection, ns: &str, q: &ChangeQuery) -> StoreResult<Changes> {
    crate::domain::Namespace::parse(ns)?;
    if q.since_seq < -1 {
        return Err(StoreError::invalid("since_seq must be at least -1"));
    }
    if !(1..=MAX_CHANGES).contains(&q.limit) {
        return Err(StoreError::invalid("limit must be 1 to 128"));
    }
    if q.kinds.len() > 8 || q.keys.len() > crate::domain::evidence::MAX_QUERY_ITEMS {
        return Err(StoreError::invalid("too many keys"));
    }
    for kind in &q.kinds {
        if kind != "redacted" {
            EventKind::parse_admissible(kind)?;
        }
    }
    for key in &q.keys {
        crate::domain::evidence::validate_key(key)?;
    }
    let tx = c.transaction()?;
    let state = namespace_state(&tx, ns)?;
    let edits: i64 = tx.query_row(
        "SELECT COALESCE(MAX(edit_count),0) FROM fact_edits WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
        [ns],
        |r| r.get(0),
    )?;
    let revision = state
        .revision
        .checked_add(edits)
        .ok_or_else(|| StoreError::record("revision overflow"))?;
    let truncated = q.since_seq > state.revision;
    let filter = |items: &[String]| -> StoreResult<Option<String>> {
        Ok(if items.is_empty() {
            None
        } else {
            Some(serde_json::to_string(items)?)
        })
    };
    let mut changes = Vec::new();
    if !truncated {
        let mut stmt = tx.prepare(
            "SELECT e.*, n.name AS namespace,
                strftime('%Y-%m-%dT%H:%M:%fZ', e.created_at, 'unixepoch') AS iso,
                (e.kind!='fact' OR EXISTS(SELECT 1 FROM facts f WHERE f.namespace_id=e.namespace_id AND f.event_id=e.id)) AS active
            FROM events e JOIN namespaces n ON n.id=e.namespace_id
            WHERE n.name=?1 AND e.seq>?2
            AND (?3 IS NULL OR e.kind IN (SELECT value FROM json_each(?3)))
            AND (?4 IS NULL OR e.fact_key IN (SELECT value FROM json_each(?4)))
            ORDER BY e.seq LIMIT ?5",
        )?;
        let rows = stmt.query_map(
            params![
                ns,
                q.since_seq,
                filter(&q.kinds)?,
                filter(&q.keys)?,
                (q.limit + 1) as i64
            ],
            |r| Ok((events::stored(r)?, r.get("iso")?, r.get("active")?)),
        )?;
        for r in rows {
            let (event, timestamp, active) = r?;
            changes.push(Change {
                event,
                active,
                timestamp,
            });
        }
    }
    let has_more = changes.len() > q.limit;
    changes.truncate(q.limit);
    let next_seq = match (has_more, changes.last()) {
        (true, Some(last)) => last.event.seq,
        _ => state.revision,
    };
    Ok(Changes {
        changes,
        next_seq,
        head_seq: state.revision,
        revision,
        state_version: state.state_version,
        has_more,
        truncated,
    })
}
