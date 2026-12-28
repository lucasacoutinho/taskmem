use crate::{
    domain::{
        EventKind, EventRecord, Namespace, StoreError, StoreResult,
        evidence::{MAX_TEXT_CHARS, REDACTED_KIND, REDACTED_TEXT, validate_key, validate_text},
    },
    features::digest::json_digest,
};
use rusqlite::{Connection, OptionalExtension, Row, Transaction, TransactionBehavior, params};
use serde::{Deserialize, Serialize};
use serde_json::json;
pub use taskmem_core::coordination::{FactPrecondition, FactVersion};

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct NamespaceState {
    pub revision: i64,
    pub state_version: i64,
    pub state_digest: String,
    pub active_count: i64,
}
pub(crate) fn source_vector(
    row: &Row,
    override_col: usize,
    text_col: usize,
    version: crate::features::unicode::UnicodeVersion,
) -> StoreResult<Vec<f64>> {
    use crate::{
        domain::evidence::DIMENSION,
        features::vector::{decode_vector_le, embed_for_version},
    };
    match row.get_ref(override_col)? {
        rusqlite::types::ValueRef::Blob(b) => decode_vector_le(b, DIMENSION),
        rusqlite::types::ValueRef::Null => {
            embed_for_version(&row.get::<_, String>(text_col)?, DIMENSION, version)
        }
        _ => Err(StoreError::record("invalid vector override")),
    }
}
pub fn namespace_state(c: &Connection, ns: &str) -> StoreResult<NamespaceState> {
    Ok(c.query_row("SELECT revision,state_version,state_digest,active_count FROM namespace_state WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",[ns],|r|Ok(NamespaceState{revision:r.get(0)?,state_version:r.get(1)?,state_digest:r.get(2)?,active_count:r.get(3)?})).optional()?.unwrap_or(NamespaceState{revision:-1,state_version:0,state_digest:String::new(),active_count:0}))
}
fn bump(tx: &Transaction, ns: &str, op: &str, seq: i64, hash: &str, delta: i64) -> StoreResult<()> {
    let prev = namespace_state(tx, ns)?;
    let revision = if op == "note" { seq } else { prev.revision };
    let version = prev
        .state_version
        .checked_add(1)
        .ok_or_else(|| StoreError::record("state version exhausted"))?;
    let digest = json_digest(&json!([prev.state_digest, op, seq, hash]))?;
    tx.execute("INSERT INTO namespace_state(namespace_id, revision, state_version, state_digest, active_count)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?, ?, ?)
        ON CONFLICT(namespace_id)
        DO UPDATE SET revision=excluded.revision, state_version=excluded.state_version,
        state_digest=excluded.state_digest, active_count=excluded.active_count",params![ns,revision,version,digest,prev.active_count.checked_add(delta).ok_or_else(||StoreError::record("active count overflow"))?])?;
    Ok(())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Note {
    pub text: String,
    pub kind: EventKind,
    pub key: Option<String>,
    pub source: Option<String>,
    pub tags: Vec<String>,
    pub pin: bool,
    pub event_time: Option<serde_json::Number>,
    pub idempotency_key: Option<String>,
}
#[derive(Debug, Clone)]
pub struct Admission {
    pub event: EventRecord,
    pub duplicate: bool,
    pub merge_due: bool,
}
pub(crate) fn stored(r: &Row) -> rusqlite::Result<EventRecord> {
    let tags_column = r.as_ref().column_index("tags")?;
    let raw: String = r.get(tags_column)?;
    let tags = serde_json::from_str(&raw).map_err(|e| {
        rusqlite::Error::FromSqlConversionFailure(
            tags_column,
            rusqlite::types::Type::Text,
            Box::new(e),
        )
    })?;
    Ok(EventRecord {
        id: r.get("id")?,
        namespace: r.get("namespace")?,
        seq: r.get("seq")?,
        text: r.get("text")?,
        kind: r.get("kind")?,
        fact_key: r.get("fact_key")?,
        source: r.get("source")?,
        tags,
        pinned: r.get("pinned")?,
        event_time: r.get("event_time")?,
        created_at: r.get("created_at")?,
        supersedes: r.get("supersedes")?,
        idempotency_key: r.get("idempotency_key")?,
    })
}
pub fn event_by_id(c: &Connection, ns: &str, id: i64) -> StoreResult<EventRecord> {
    Ok(c.query_row(
        "SELECT *, (SELECT name FROM namespaces WHERE id=namespace_id) AS namespace FROM events WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND id=?",
        params![ns, id],
        stored,
    )?)
}
pub fn event_at(c: &Connection, ns: &str, seq: i64) -> StoreResult<EventRecord> {
    Ok(c.query_row(
        "SELECT *, (SELECT name FROM namespaces WHERE id=namespace_id) AS namespace FROM events WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND seq=?",
        params![ns, seq],
        stored,
    )?)
}
pub fn events(c: &Connection, ns: &str) -> StoreResult<Vec<EventRecord>> {
    let mut s = c.prepare("SELECT *, (SELECT name FROM namespaces WHERE id=namespace_id) AS namespace FROM events WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) ORDER BY seq")?;
    Ok(s.query_map([ns], stored)?
        .collect::<rusqlite::Result<_>>()?)
}
pub fn admit(conn: &mut Connection, ns: &str, note: &Note, now: f64) -> StoreResult<Admission> {
    admit_conditional(conn, ns, note, None, now)
}

/// Admits `note` when `precondition` holds over the current fact for its key.
///
/// The idempotency replay check runs first, so a retried conditional write returns its original
/// receipt. The precondition then runs before keyed deduplication, inside the same writer
/// transaction as the insert. A failed precondition is a conflict whose detail carries the
/// current fact's sequence, value revision, value and source.
pub fn admit_conditional(
    conn: &mut Connection,
    ns: &str,
    note: &Note,
    precondition: Option<FactPrecondition>,
    now: f64,
) -> StoreResult<Admission> {
    let checked = Checked::new(ns, note, precondition, now)?;
    let tx = crate::storage::io::sqlite::writer(conn)?;
    let admission = admit_in(&tx, ns, note, &checked)?;
    if !admission.duplicate {
        tx.commit()?;
    }
    Ok(admission)
}

/// A note that passed validation, with its request hash.
pub(crate) struct Checked {
    hash: String,
    tags: Vec<String>,
    event_time: f64,
    now: f64,
    precondition: Option<FactPrecondition>,
}

impl Checked {
    pub(crate) fn new(
        ns: &str,
        note: &Note,
        precondition: Option<FactPrecondition>,
        now: f64,
    ) -> StoreResult<Self> {
        validate_note(ns, note, precondition)?;
        let mut tags: Vec<String> = Vec::new();
        for tag in &note.tags {
            validate_text(tag, "tag", 100)?;
            if !tags.contains(tag) {
                tags.push(tag.clone());
            }
        }
        let event_time = match &note.event_time {
            Some(t) => t
                .as_f64()
                .ok_or_else(|| StoreError::invalid("invalid event_time"))?,
            None => now,
        };
        if !now.is_finite() || !event_time.is_finite() {
            return Err(StoreError::invalid("non-finite timestamp"));
        }
        let hash = json_digest(
            &json!({"text":note.text,"kind":note.kind.as_str(),"key":note.key,"source":note.source,"tags":tags,"pin":note.pin,"event_time":note.event_time}),
        )?;
        Ok(Self {
            hash,
            tags,
            event_time,
            now,
            precondition,
        })
    }
}

fn validate_note(ns: &str, note: &Note, precondition: Option<FactPrecondition>) -> StoreResult<()> {
    Namespace::parse(ns)?;
    validate_text(&note.text, "text", MAX_TEXT_CHARS)?;
    let kind = note.kind.as_str();
    EventKind::parse_admissible(kind)?;
    match (note.kind, note.key.as_deref()) {
        (EventKind::Fact, Some(key)) => validate_key(key)?,
        (EventKind::Fact, None) | (_, Some(_)) => {
            return Err(StoreError::invalid("only facts require a key"));
        }
        _ => (),
    }
    if let Some(s) = &note.source {
        validate_text(s, "source", 2048)?;
    }
    if let Some(s) = &note.idempotency_key {
        validate_text(s, "idempotency_key", 500)?;
    }
    if note.tags.len() > 32 {
        return Err(StoreError::invalid("at most 32 tags"));
    }
    if precondition.is_some() && note.kind != EventKind::Fact {
        return Err(StoreError::invalid("preconditions apply only to facts"));
    }
    Ok(())
}

/// Runs one admission inside the caller's writer transaction without committing it.
pub(crate) fn admit_in(
    tx: &Transaction,
    ns: &str,
    note: &Note,
    checked: &Checked,
) -> StoreResult<Admission> {
    let Checked {
        hash,
        tags,
        event_time,
        now,
        precondition,
    } = checked;
    let (hash, event_time, now) = (hash.as_str(), *event_time, *now);
    let kind = note.kind.as_str();
    super::schema::intern(tx, ns)?;
    if let Some(key) = &note.idempotency_key {
        let prior = tx
            .query_row(
                "SELECT id,request_hash FROM events WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND idempotency_key=?",
                params![ns, key],
                |r| Ok((r.get::<_, i64>(0)?, r.get::<_, String>(1)?)),
            )
            .optional()?;
        if let Some((id, old)) = prior {
            if old != hash {
                return Err(StoreError::conflict(
                    "idempotency_key already used for different input",
                ));
            }
            return Ok(Admission {
                event: event_by_id(tx, ns, id)?,
                duplicate: true,
                merge_due: false,
            });
        }
    }
    let mut supersedes = None;
    if let Some(k) = &note.key {
        let prior = current_fact(tx, ns, k, precondition.is_some())?;
        if let Some(pre) = precondition {
            let version = prior.as_ref().map(CurrentFact::version).transpose()?;
            if !pre.holds(version) {
                return Err(precondition_failed(k, *pre, prior.as_ref()));
            }
        }
        if let Some(CurrentFact {
            id, seq, hash: old, ..
        }) = prior
        {
            if note.idempotency_key.is_none() && old == hash {
                return Ok(Admission {
                    event: event_by_id(tx, ns, id)?,
                    duplicate: true,
                    merge_due: false,
                });
            }
            supersedes = Some(id);
            tx.execute(
                "DELETE FROM summaries WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND lo<=?2 AND hi>=?2",
                params![ns, seq],
            )?;
        }
    }
    let encoder = super::schema::namespace_encoder(tx, ns)?;
    let seq = namespace_state(tx, ns)?
        .revision
        .checked_add(1)
        .ok_or_else(|| StoreError::record("namespace sequence exhausted"))?;
    tx.execute(
        "INSERT INTO events(namespace_id, seq, text, kind, fact_key, source, tags, pinned, event_time,
        created_at, supersedes, idempotency_key, request_hash, feature_version)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
        params![
            ns,
            seq,
            note.text,
            kind,
            note.key,
            note.source,
            serde_json::to_string(tags)?,
            note.pin,
            event_time,
            now,
            supersedes,
            note.idempotency_key,
            hash,
            encoder
        ],
    )?;
    let id = tx.last_insert_rowid();
    tx.execute(
        "INSERT INTO event_fts(rowid,text) VALUES(?,?)",
        params![id, note.text],
    )?;
    if let Some(key) = &note.key {
        tx.execute(
            "INSERT INTO facts(namespace_id, fact_key, event_id)
            VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?)
            ON CONFLICT(namespace_id, fact_key)
            DO UPDATE SET event_id=excluded.event_id",
            params![ns, key, id],
        )?;
    }
    bump(tx, ns, "note", seq, hash, i64::from(supersedes.is_none()))?;
    let event = event_by_id(tx, ns, id)?;
    Ok(Admission {
        event,
        duplicate: false,
        merge_due: seq % 2 == 1,
    })
}

/// The current fact for a key as the admission transaction sees it.
struct CurrentFact {
    id: i64,
    seq: i64,
    revision: i64,
    hash: String,
    text: String,
    source: Option<String>,
}

impl CurrentFact {
    fn version(&self) -> StoreResult<FactVersion> {
        let unsigned =
            |v: i64| u64::try_from(v).map_err(|_| StoreError::record("negative fact sequence"));
        Ok(FactVersion {
            seq: unsigned(self.seq)?,
            revision: unsigned(self.revision)?,
        })
    }
}

// The value revision is the fact's sequence until an in-place revision raises it. Only
// conditional writes read it, because fact_edits has no index by source sequence.
const CURRENT_FACT: &str = "SELECT e.id, e.seq,
        CASE WHEN ?3 THEN COALESCE((SELECT MAX(x.revision) FROM fact_edits x
            WHERE x.namespace_id=f.namespace_id AND x.source_seq=e.seq), e.seq) ELSE e.seq END,
        e.request_hash, e.text, e.source
    FROM facts f JOIN events e ON e.id=f.event_id AND e.namespace_id=f.namespace_id
    WHERE f.namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND f.fact_key=?2";

fn current_fact(
    c: &Connection,
    ns: &str,
    key: &str,
    with_revision: bool,
) -> StoreResult<Option<CurrentFact>> {
    Ok(
        c.query_row(CURRENT_FACT, params![ns, key, with_revision], |r| {
            Ok(CurrentFact {
                id: r.get(0)?,
                seq: r.get(1)?,
                revision: r.get(2)?,
                hash: r.get(3)?,
                text: r.get(4)?,
                source: r.get(5)?,
            })
        })
        .optional()?,
    )
}

/// The current fact version for `key`, for callers that build a precondition from a read.
pub fn fact_version(c: &Connection, ns: &str, key: &str) -> StoreResult<Option<FactVersion>> {
    current_fact(c, ns, key, true)?
        .as_ref()
        .map(CurrentFact::version)
        .transpose()
}

fn precondition_failed(
    key: &str,
    expected: FactPrecondition,
    current: Option<&CurrentFact>,
) -> StoreError {
    let expected = match expected {
        FactPrecondition::Absent => json!({"if_absent": true}),
        FactPrecondition::Current { seq, revision } => {
            json!({"expected_seq": seq, "expected_revision": revision})
        }
    };
    let current = current.map(
        |f| json!({"seq": f.seq, "revision": f.revision, "value": f.text, "source": f.source}),
    );
    StoreError::conflict("fact precondition failed").with_detail(json!({
        "type": "fact_precondition_failed",
        "key": key,
        "expected": expected,
        "current": current,
    }))
}

#[derive(Debug)]
pub struct Edit {
    pub event: EventRecord,
    pub changed: bool,
    pub summaries_invalidated: usize,
    pub index_invalidated: bool,
    pub dropped_sidecar: Option<String>,
}
pub fn edit(
    conn: &mut Connection,
    ns: &str,
    seq: i64,
    replacement: Option<&str>,
) -> StoreResult<Edit> {
    if let Some(text) = replacement {
        validate_text(text, "text", MAX_TEXT_CHARS)?;
    }
    let text = replacement.unwrap_or(REDACTED_TEXT);
    let tx = crate::storage::io::sqlite::writer(conn)?;
    let encoder = super::schema::namespace_encoder(&tx, ns)?;
    let event = event_at(&tx, ns, seq)?;
    if event.kind == REDACTED_KIND && replacement.is_some() {
        return Err(StoreError::invalid("cannot revise redacted source"));
    }
    if replacement == Some(&event.text) || event.kind == REDACTED_KIND {
        return Ok(Edit {
            event,
            changed: false,
            summaries_invalidated: 0,
            index_invalidated: false,
            dropped_sidecar: None,
        });
    }
    if event.kind == "fact" {
        let count: i64 = tx.query_row(
            "SELECT COALESCE(MAX(edit_count),0) FROM fact_edits WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
            [ns],
            |r| r.get(0),
        )?;
        let count = count
            .checked_add(1)
            .ok_or_else(|| StoreError::record("edit counter exhausted"))?;
        let revision = namespace_state(&tx, ns)?
            .revision
            .checked_add(count)
            .ok_or_else(|| StoreError::record("revision exhausted"))?;
        tx.execute(
            "INSERT INTO fact_edits(namespace_id,revision,edit_count,source_seq) VALUES((SELECT id FROM namespaces WHERE name=?),?,?,?)",
            params![ns, revision, count, seq],
        )?;
    }
    tx.execute(
        "INSERT INTO event_fts(event_fts,rowid,text) VALUES('delete',?,?)",
        params![event.id, event.text],
    )?;
    tx.execute(
        "DELETE FROM event_vector_overrides WHERE event_id=?",
        [event.id],
    )?;
    if replacement.is_some() {
        let hash =
            json_digest(&json!({"revised":text,"kind":event.kind,"key":event.fact_key,"seq":seq}))?;
        tx.execute(
            "UPDATE events SET text=?,request_hash=?,feature_version=? WHERE id=?",
            params![text, hash, encoder, event.id],
        )?;
        tx.execute(
            "INSERT INTO event_fts(rowid,text) VALUES(?,?)",
            params![event.id, text],
        )?;
        bump(&tx, ns, "revise", seq, &hash, 0)?;
    } else {
        let current = tx.execute(
            "DELETE FROM facts WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND event_id=?",
            params![ns, event.id],
        )? > 0;
        let hash = json_digest(&json!({"redacted":event.id}))?;
        tx.execute("UPDATE events SET text=?, kind='redacted', fact_key=NULL, source=NULL, tags='[]', pinned=0,
            request_hash=?, feature_version=?
            WHERE id=?",params![text,hash,encoder,event.id])?;
        bump(
            &tx,
            ns,
            "redact",
            seq,
            &hash,
            -i64::from(current || event.kind != "fact"),
        )?;
    }
    tx.execute(
        "UPDATE recall_feedback_v1 SET target_seq=NULL WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND target_seq=?",
        params![ns, seq],
    )?;
    let summaries_invalidated = tx.execute(
        "DELETE FROM summaries WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND lo<=?2 AND hi>=?2",
        params![ns, seq],
    )?;
    let dropped_sidecar = tx
        .query_row(
            "SELECT sidecar_relpath FROM snapshots WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
            [ns],
            |r| r.get(0),
        )
        .optional()?
        .flatten();
    let index_invalidated = tx.execute(
        "DELETE FROM snapshots WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
        [ns],
    )? > 0;
    let event = event_by_id(&tx, ns, event.id)?;
    tx.commit()?;
    Ok(Edit {
        event,
        changed: true,
        summaries_invalidated,
        index_invalidated,
        dropped_sidecar,
    })
}

macro_rules! stored_row {
    ($name:ident {$($field:ident : $ty:ty),+ $(,)?}) => {
        #[derive(Debug,Clone,PartialEq,Serialize,Deserialize)]
        pub struct $name {$(pub $field:$ty),+}
        impl $name {
            fn row(r:&Row<'_>)->rusqlite::Result<Self>{
                Ok(Self{$($field:r.get(stringify!($field))?),+})
            }
        }
    };
}
fn list<T>(
    c: &Connection,
    sql: &str,
    p: impl rusqlite::Params,
    read: fn(&Row<'_>) -> rusqlite::Result<T>,
) -> StoreResult<Vec<T>> {
    let mut s = c.prepare(sql)?;
    Ok(s.query_map(p, read)?.collect::<rusqlite::Result<_>>()?)
}
stored_row!(Summary {
    namespace: String,
    lo: i64,
    hi: i64,
    text: String,
    source_digest: String,
    updated_at: f64
});
pub fn summaries(c: &Connection, ns: &str) -> StoreResult<Vec<Summary>> {
    list(
        c,
        "SELECT *, (SELECT name FROM namespaces WHERE id=namespace_id) AS namespace FROM summaries WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) ORDER BY lo,hi",
        [ns],
        Summary::row,
    )
}
pub fn put_summary(c: &Transaction, s: &Summary) -> StoreResult<()> {
    super::schema::intern(c, &s.namespace)?;
    c.execute(
        "INSERT INTO summaries(namespace_id, lo, hi, text, source_digest, updated_at)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?, ?, ?, ?)
        ON CONFLICT(namespace_id, lo, hi)
        DO UPDATE SET text=excluded.text, source_digest=excluded.source_digest,
        updated_at=excluded.updated_at",
        params![
            s.namespace,
            s.lo,
            s.hi,
            s.text,
            s.source_digest,
            s.updated_at
        ],
    )?;
    Ok(())
}
pub fn forget_summary(c: &Connection, ns: &str, lo: i64, hi: i64) -> StoreResult<bool> {
    Ok(c.execute(
        "DELETE FROM summaries WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND lo=? AND hi=?",
        params![ns, lo, hi],
    )? > 0)
}
stored_row!(Snapshot {
    namespace:String,
    revision:i64,
    state_version:i64,
    state_digest:String,
    feature_version:String,
    format_version:i64,
    sidecar_relpath:Option<String>,
    file_bytes:i64,
    file_sha256:String,
    summary_json:String,
    data:Option<Vec<u8>>,
    created_at:f64,
});
pub fn snapshot(c: &Connection, ns: &str) -> StoreResult<Option<Snapshot>> {
    Ok(c.query_row("SELECT (SELECT name FROM namespaces WHERE id=namespace_id) AS namespace, revision, state_version, state_digest, feature_version, format_version,
        sidecar_relpath, file_bytes, file_sha256, summary_json, CAST(data AS BLOB) AS data, created_at
        FROM snapshots
        WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",[ns],Snapshot::row).optional()?)
}
pub fn put_snapshot(c: &Transaction, s: &Snapshot) -> StoreResult<()> {
    super::schema::intern(c, &s.namespace)?;
    let state = namespace_state(c, &s.namespace)?;
    if (s.revision, s.state_version, &s.state_digest)
        != (state.revision, state.state_version, &state.state_digest)
    {
        return Err(StoreError::stale_revision(
            "sources changed during consolidation",
        ));
    }
    c.execute(
        "INSERT INTO snapshots(namespace_id, revision, state_version, state_digest, feature_version,
        format_version, sidecar_relpath, file_bytes, file_sha256, summary_json, data, created_at)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
        ON CONFLICT(namespace_id)
        DO UPDATE SET revision=excluded.revision, state_version=excluded.state_version,
        state_digest=excluded.state_digest, feature_version=excluded.feature_version,
        format_version=excluded.format_version, sidecar_relpath=excluded.sidecar_relpath,
        file_bytes=excluded.file_bytes, file_sha256=excluded.file_sha256,
        summary_json=excluded.summary_json, data=excluded.data, created_at=excluded.created_at",
        params![
            s.namespace,
            s.revision,
            s.state_version,
            s.state_digest,
            s.feature_version,
            s.format_version,
            s.sidecar_relpath,
            s.file_bytes,
            s.file_sha256,
            s.summary_json,
            s.data,
            s.created_at
        ],
    )?;
    Ok(())
}
stored_row!(Feedback {
    namespace:String,
    observation_key:String,
    request_hash:String,
    target_seq:Option<i64>,
    hybrid:bool,
    lexical:bool,
    metric:bool,
});
pub fn feedback(c: &Connection, ns: &str, limit: u32) -> StoreResult<Vec<Feedback>> {
    list(
        c,
        "SELECT *, (SELECT name FROM namespaces WHERE id=namespace_id) AS namespace FROM recall_feedback_v1 WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) ORDER BY id DESC LIMIT ?",
        params![ns, limit],
        Feedback::row,
    )
}
pub fn record_feedback(c: &Transaction, f: &Feedback) -> StoreResult<bool> {
    super::schema::intern(c, &f.namespace)?;
    let prior: Option<String> = c
        .query_row(
            "SELECT request_hash FROM recall_feedback_v1 WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND observation_key=?",
            params![f.namespace, f.observation_key],
            |r| r.get(0),
        )
        .optional()?;
    if let Some(hash) = prior {
        if hash != f.request_hash {
            return Err(StoreError::conflict("observation identity conflict"));
        }
        return Ok(false);
    }
    c.execute("INSERT INTO recall_feedback_v1(namespace_id, observation_key, request_hash, target_seq, hybrid,
        lexical, metric)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?, ?, ?, ?, ?)",params![f.namespace,f.observation_key,f.request_hash,f.target_seq,f.hybrid,f.lexical,f.metric])?;
    Ok(true)
}
stored_row!(ProfileTurn {
    owner:String,
    conversation:String,
    turn_id:String,
    request_hash:String,
    events:Option<String>,
    pending:Option<String>,
});
pub fn profile_turns(c: &Connection, owner: &str) -> StoreResult<Vec<ProfileTurn>> {
    list(
        c,
        "SELECT * FROM profile_turns WHERE owner=? ORDER BY id",
        [owner],
        ProfileTurn::row,
    )
}
pub fn record_turn(c: &Transaction, t: &ProfileTurn) -> StoreResult<bool> {
    let prior: Option<String> = c
        .query_row(
            "SELECT request_hash FROM profile_turns WHERE owner=? AND conversation=? AND turn_id=?",
            params![t.owner, t.conversation, t.turn_id],
            |r| r.get(0),
        )
        .optional()?;
    if let Some(hash) = prior {
        if hash != t.request_hash {
            return Err(StoreError::conflict("turn identity conflict"));
        }
        return Ok(false);
    }
    c.execute(
        "INSERT INTO profile_turns(owner, conversation, turn_id, request_hash, events, pending)
        VALUES(?, ?, ?, ?, ?, ?)",
        params![
            t.owner,
            t.conversation,
            t.turn_id,
            t.request_hash,
            t.events,
            t.pending
        ],
    )?;
    Ok(true)
}
stored_row!(AttachedThread {
    thread:String,
    workspace:String,
    granularity:Option<String>,
});
pub fn attached(c: &Connection, ns: &str) -> StoreResult<Vec<AttachedThread>> {
    list(
        c,
        "SELECT thread, workspace, granularity
            FROM lcode_threads
            LEFT JOIN lcode_retrieval USING(namespace_id, thread)
            WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)
            ORDER BY thread",
        [ns],
        AttachedThread::row,
    )
}
pub fn attach(c: &Transaction, ns: &str, t: &AttachedThread) -> StoreResult<()> {
    super::schema::intern(c, ns)?;
    c.execute(
        "INSERT INTO lcode_threads(namespace_id, thread, workspace)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?)
        ON CONFLICT(namespace_id, thread) DO NOTHING",
        params![ns, t.thread, t.workspace],
    )?;
    let root: String = c.query_row(
        "SELECT workspace FROM lcode_threads WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND thread=?",
        params![ns, t.thread],
        |r| r.get(0),
    )?;
    if root != t.workspace {
        return Err(StoreError::conflict(
            "thread already attached to another workspace",
        ));
    }
    if let Some(mode) = &t.granularity {
        c.execute(
            "INSERT INTO lcode_retrieval(namespace_id, thread, granularity)
            VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?)
            ON CONFLICT(namespace_id, thread)
            DO UPDATE SET granularity=excluded.granularity",
            params![ns, t.thread, mode],
        )?;
    }
    Ok(())
}
pub fn detach(c: &Connection, ns: &str, thread: &str) -> StoreResult<bool> {
    Ok(c.execute(
        "DELETE FROM lcode_threads WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND thread=?",
        params![ns, thread],
    )? > 0)
}
stored_row!(TaskCheck {
    thread:String,
    item:String,
    digest:String,
    progress:String,
    blocker:Option<String>,
    next_check:Option<String>,
});
pub fn checks(c: &Connection, ns: &str, thread: &str) -> StoreResult<Vec<TaskCheck>> {
    list(
        c,
        "SELECT * FROM lcode_checks WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND thread=? ORDER BY item",
        params![ns, thread],
        TaskCheck::row,
    )
}
pub fn put_check(c: &Transaction, ns: &str, t: &TaskCheck) -> StoreResult<bool> {
    let count = c.execute(
        "INSERT INTO lcode_checks(namespace_id, thread, item, digest, progress, blocker, next_check)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?, ?, ?, ?, ?)
        ON CONFLICT(namespace_id, thread, item) DO NOTHING",
        params![
            ns,
            t.thread,
            t.item,
            t.digest,
            t.progress,
            t.blocker,
            t.next_check
        ],
    )?;
    if count == 0
        && c.query_row(
            "SELECT * FROM lcode_checks WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND thread=? AND item=?",
            params![ns, t.thread, t.item],
            TaskCheck::row,
        )? != *t
    {
        return Err(StoreError::conflict("task check identity conflict"));
    }
    Ok(count != 0)
}
stored_row!(ReplyTime {
    thread: String,
    output_at: i64
});
pub fn replies(c: &Connection, ns: &str) -> StoreResult<Vec<ReplyTime>> {
    list(
        c,
        "SELECT * FROM lcode_replies WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) ORDER BY thread",
        [ns],
        ReplyTime::row,
    )
}

pub fn has_recent_deliberate_note(
    c: &Connection,
    ns: &str,
    output_at_ms: i64,
) -> StoreResult<bool> {
    let output_at = output_at_ms as f64 / 1000.0;
    Ok(c.query_row(
        "SELECT EXISTS(SELECT 1 FROM events e
         WHERE e.namespace_id=(SELECT id FROM namespaces WHERE name=?1)
         AND e.kind IN ('note','decision','observation','fact','error','procedure')
         AND e.created_at BETWEEN ?2 - 600 AND ?2 + 120
         AND NOT EXISTS(SELECT 1 FROM json_each(e.tags) WHERE value='auto'))",
        params![ns, output_at],
        |row| row.get(0),
    )?)
}
// Some storage callers already own a transaction. Standalone writes reserve one
// so a namespace purge cannot interleave between interning and the child insert.
fn write_in_namespace(
    c: &Connection,
    ns: &str,
    sql: &str,
    p: impl rusqlite::Params,
) -> StoreResult<()> {
    let tx = c
        .is_autocommit()
        .then(|| Transaction::new_unchecked(c, TransactionBehavior::Immediate))
        .transpose()?;
    super::schema::intern(c, ns)?;
    c.execute(sql, p)?;
    if let Some(tx) = tx {
        tx.commit()?;
    }
    Ok(())
}

pub fn put_reply(c: &Connection, ns: &str, t: &ReplyTime) -> StoreResult<()> {
    write_in_namespace(
        c,
        ns,
        "INSERT INTO lcode_replies(namespace_id, thread, output_at)
        VALUES((SELECT id FROM namespaces WHERE name=?), ?, ?)
        ON CONFLICT(namespace_id, thread)
        DO UPDATE SET output_at=excluded.output_at",
        params![ns, t.thread, t.output_at],
    )
}
stored_row!(ReadCount {
    day:String,
    tool:String,
    repository:Option<String>,
    reads:i64,
    hits:i64,
    last_at:f64,
});
pub fn read_counts(c: &Connection, ns: &str) -> StoreResult<Vec<ReadCount>> {
    list(
        c,
        "SELECT * FROM read_counts WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) ORDER BY day,tool",
        [ns],
        ReadCount::row,
    )
}
pub fn record_read(
    c: &Connection,
    ns: &str,
    tool: &str,
    repository: Option<&str>,
    returned: u32,
    now: f64,
) -> StoreResult<()> {
    add_read_counts(
        c,
        ns,
        tool,
        repository,
        &ReadDelta {
            reads: 1,
            hits: u64::from(returned > 0),
            last_at: now,
        },
    )
}

pub(crate) struct ReadDelta {
    pub reads: u64,
    pub hits: u64,
    pub last_at: f64,
}

pub(crate) fn add_read_counts(
    c: &Connection,
    ns: &str,
    tool: &str,
    repository: Option<&str>,
    delta: &ReadDelta,
) -> StoreResult<()> {
    write_in_namespace(
        c,
        ns,
        "INSERT INTO read_counts(namespace_id, day, tool, repository, reads, hits, last_at)
        VALUES((SELECT id FROM namespaces WHERE name=?1), date(?7, 'unixepoch'), ?2, ?3, ?4, ?5, ?6)
        ON CONFLICT(namespace_id, day, tool)
        DO UPDATE SET reads=reads+excluded.reads, hits=hits+excluded.hits,
        repository=CASE WHEN excluded.last_at >= last_at OR repository IS NULL
                        THEN COALESCE(excluded.repository, repository) ELSE repository END,
        last_at=MAX(last_at, excluded.last_at)",
        params![
            ns,
            tool,
            repository,
            delta.reads,
            delta.hits,
            delta.last_at,
            delta.last_at.floor()
        ],
    )
}
