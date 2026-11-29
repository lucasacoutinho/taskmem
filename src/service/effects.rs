//! Materialize already admitted v1 records. An effect carries the assigned
//! source identity, clock readings and model bytes. Public admission is never
//! called during replay. The version-4 journal stores cursor, source directory
//! and receipt metadata under an owner outside the legal profile-owner grammar.
use super::Store;
use crate::{
    domain::{
        RegisterPromotionMode, StoreError, StoreResult,
        evidence::{MAX_TEXT_CHARS, REDACTED_TEXT, validate_key, validate_text},
    },
    features::digest::{canonical_json, json_digest, sha256_hex},
    math::theory::{self, ModelState},
    platform::locks::{ExclusiveFile, arena_supported},
    storage::{
        arena, events,
        io::filesystem::{SidecarDir, write_all_at},
        schema,
    },
};
use rusqlite::{Connection, OptionalExtension, Transaction, TransactionBehavior, params};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::path::Path;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SourceV1 {
    pub id: i64,
    pub seq: i64,
    pub source_version: u64,
    pub text: String,
    pub key: String,
    pub kind: String,
    #[serde(default = "current")]
    pub active: bool,
    pub supersedes: Option<i64>,
    pub created_at: f64,
    pub event_time: f64,
    pub tags: Vec<String>,
    pub pin: bool,
    pub source: Option<String>,
}
fn current() -> bool {
    true
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ReceiptV1 {
    pub space: String,
    pub lineage: String,
    pub operation_id: String,
    pub fingerprint: String,
    pub position: i64,
    pub evidence_revision: i64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source_id: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub model: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub model_version: Option<u64>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ModelV1 {
    pub name: String,
    pub version: u64,
    pub payload_hex: String,
    pub bits: u32,
    pub last_request: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub specification: Option<Value>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckpointV1 {
    pub space: String,
    pub lineage: String,
    pub position: i64,
    pub evidence_revision: i64,
    pub sources: Vec<SourceV1>,
    pub receipts: Vec<ReceiptV1>,
    pub model: ModelV1,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(tag = "effect", rename_all = "snake_case")]
pub enum EffectV1 {
    AssignNewCurrentFact {
        source: SourceV1,
        prior_current: Option<i64>,
    },
    SetModelState {
        prior_model_version: u64,
        state: ModelV1,
    },
    EditSource {
        id: i64,
        seq: i64,
        prior_source_version: u64,
        source_version: u64,
        text: String,
        invalidate_pins_including_seq: i64,
    },
    RedactSource {
        id: i64,
        seq: i64,
        prior_source_version: u64,
        source_version: u64,
        invalidate_pins_including_seq: i64,
    },
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BatchV1 {
    pub position: i64,
    pub previous: i64,
    #[serde(flatten)]
    pub effect: EffectV1,
    pub receipt: ReceiptV1,
}
const OWNER: &str = "\0taskmem/materializer/v1";
fn conflict() -> StoreError {
    StoreError::conflict("committed effect does not match the materialized prefix")
}
fn put(c: &Connection, ns: &str, key: &str, value: &Value) -> StoreResult<()> {
    c.execute(
        "INSERT INTO profile_turns(owner,conversation,turn_id,request_hash,pending)
        VALUES(?,?,?,?,?)
        ON CONFLICT(owner,conversation,turn_id)
        DO UPDATE SET request_hash=excluded.request_hash,pending=excluded.pending",
        params![OWNER, ns, key, json_digest(value)?, canonical_json(value)?],
    )?;
    Ok(())
}
fn get(c: &Connection, ns: &str, key: &str) -> StoreResult<Option<Value>> {
    let raw: Option<String> = c
        .query_row(
            "SELECT pending FROM profile_turns WHERE owner=? AND conversation=? AND turn_id=?",
            params![OWNER, ns, key],
            |r| r.get(0),
        )
        .optional()?;
    Ok(raw.map(|s| serde_json::from_str(&s)).transpose()?)
}
fn blob(text: &str) -> StoreResult<Vec<u8>> {
    hex::decode(text).map_err(|_| StoreError::invalid("invalid payload hex"))
}
fn bump(c: &Connection, ns: &str, op: &str, seq: i64, hash: &str, delta: i64) -> StoreResult<()> {
    schema::intern(c, ns)?;
    let prior = events::namespace_state(c, ns)?;
    let digest = json_digest(&json!([prior.state_digest, op, seq, hash]))?;
    c.execute("INSERT INTO namespace_state(namespace_id,revision,state_version,state_digest,active_count)
        VALUES((SELECT id FROM namespaces WHERE name=?),?,?,?,?)
        ON CONFLICT(namespace_id)
        DO UPDATE SET revision=excluded.revision,state_version=excluded.state_version,state_digest=excluded.state_digest,active_count=excluded.active_count",params![ns,if op=="note"{seq}else{prior.revision},prior.state_version.checked_add(1).ok_or_else(conflict)?,digest,prior.active_count.checked_add(delta).ok_or_else(conflict)?])?;
    Ok(())
}
fn evidence_revision(c: &Connection, ns: &str) -> StoreResult<i64> {
    let edits: i64 = c.query_row(
        "SELECT coalesce(max(edit_count),0) FROM fact_edits WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
        [ns],
        |r| r.get(0),
    )?;
    events::namespace_state(c, ns)?
        .revision
        .checked_add(edits)
        .ok_or_else(conflict)
}
fn insert_fact(
    c: &Connection,
    ns: &str,
    s: &SourceV1,
    prior: Option<i64>,
    request: &str,
    op: Option<&str>,
) -> StoreResult<()> {
    validate_key(&s.key)?;
    validate_text(&s.text, "text", MAX_TEXT_CHARS)?;
    schema::intern(c, ns)?;
    let actual: Option<i64> = c
        .query_row(
            "SELECT event_id FROM facts WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND fact_key=?",
            params![ns, s.key],
            |r| r.get(0),
        )
        .optional()?;
    if s.kind != "fact"
        || s.id <= 0
        || s.source_version == 0
        || !s.created_at.is_finite()
        || !s.event_time.is_finite()
        || !s.active
        || actual != prior
        || s.supersedes != actual
        || events::namespace_state(c, ns)?.revision.checked_add(1) != Some(s.seq)
    {
        return Err(conflict());
    }
    let enc = schema::namespace_encoder(c, ns)?;
    c.execute("INSERT INTO events(id,namespace_id,seq,text,kind,fact_key,source,tags,pinned,event_time,created_at,supersedes,idempotency_key,request_hash,feature_version)
        VALUES(?,(SELECT id FROM namespaces WHERE name=?),?,?,?,?,?,?,?,?,?,?,?,?,?)",params![s.id,ns,s.seq,s.text,s.kind,s.key,s.source,serde_json::to_string(&s.tags)?,s.pin,s.event_time,s.created_at,s.supersedes,op,request,enc])?;
    c.execute(
        "INSERT INTO event_fts(rowid,text) VALUES(?,?)",
        params![s.id, s.text],
    )?;
    c.execute(
        "INSERT INTO facts(namespace_id,fact_key,event_id)
        VALUES((SELECT id FROM namespaces WHERE name=?),?,?)
        ON CONFLICT(namespace_id,fact_key)
        DO UPDATE SET event_id=excluded.event_id",
        params![ns, s.key, s.id],
    )?;
    if let Some(id) = actual {
        let p = events::event_by_id(c, ns, id)?;
        c.execute(
            "DELETE FROM summaries WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND lo<=?2 AND hi>=?2",
            params![ns, p.seq],
        )?;
    }
    put(
        c,
        ns,
        &format!("source/{}", s.id),
        &json!({
            "seq": s.seq, "version": s.source_version, "redacted": false,
            "content_sha256": sha256_hex(s.text.as_bytes())
        }),
    )?;
    bump(c, ns, "note", s.seq, request, i64::from(actual.is_none()))
}
fn edit(
    c: &Connection,
    ns: &str,
    id: i64,
    seq: i64,
    versions: (u64, u64),
    replacement: Option<&str>,
    invalidated: i64,
) -> StoreResult<()> {
    let (prior, version) = versions;
    let directory = get(c, ns, &format!("source/{id}"))?.ok_or_else(conflict)?;
    if directory["seq"] != seq
        || directory["version"] != prior
        || directory["redacted"] == true
        || prior.checked_add(1) != Some(version)
        || invalidated != seq
    {
        return Err(conflict());
    }
    let event = events::event_at(c, ns, seq)?;
    if event.id != id
        || event.kind != "fact"
        || directory["content_sha256"] != sha256_hex(event.text.as_bytes())
    {
        return Err(conflict());
    }
    let text = replacement.unwrap_or(REDACTED_TEXT);
    validate_text(text, "text", MAX_TEXT_CHARS)?;
    let rev = evidence_revision(c, ns)?
        .checked_add(1)
        .ok_or_else(conflict)?;
    c.execute("INSERT INTO fact_edits(namespace_id,revision,edit_count,source_seq) SELECT (SELECT id FROM namespaces WHERE name=?1),?2,coalesce(max(edit_count),0)+1,?3
        FROM fact_edits
        WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?1)",params![ns,rev,seq])?;
    let enc = schema::namespace_encoder(c, ns)?;
    c.execute(
        "INSERT INTO event_fts(event_fts,rowid,text) VALUES('delete',?,?)",
        params![id, event.text],
    )?;
    c.execute("DELETE FROM event_vector_overrides WHERE event_id=?", [id])?;
    if replacement.is_some() {
        let hash =
            json_digest(&json!({"revised":text,"kind":event.kind,"key":event.fact_key,"seq":seq}))?;
        c.execute(
            "UPDATE events SET text=?,request_hash=?,feature_version=? WHERE id=?",
            params![text, hash, enc, id],
        )?;
        c.execute(
            "INSERT INTO event_fts(rowid,text) VALUES(?,?)",
            params![id, text],
        )?;
        bump(c, ns, "revise", seq, &hash, 0)?;
    } else {
        let hash = json_digest(&json!({"redacted":id}))?;
        let active = c.execute(
            "DELETE FROM facts WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND event_id=?",
            params![ns, id],
        )?;
        c.execute("UPDATE events SET text=?,kind='redacted',fact_key=NULL,source=NULL,tags='[]',pinned=0,request_hash=?,feature_version=?
            WHERE id=?",params![text,hash,enc,id])?;
        bump(c, ns, "redact", seq, &hash, -(active as i64))?;
    }
    c.execute(
        "DELETE FROM summaries WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND lo<=?2 AND hi>=?2",
        params![ns, seq],
    )?;
    c.execute(
        "DELETE FROM snapshots WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
        [ns],
    )?;
    c.execute(
        "UPDATE recall_feedback_v1 SET target_seq=NULL WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND target_seq=?",
        params![ns, seq],
    )?;
    c.execute("INSERT INTO event_fts(event_fts) VALUES('rebuild')", [])?;
    put(
        c,
        ns,
        &format!("source/{id}"),
        &json!({
            "seq": seq, "version": version, "redacted": replacement.is_none(),
            "content_sha256": replacement.map(|s| sha256_hex(s.as_bytes()))
        }),
    )
}
// Publish authoritative normalized arena bytes via a fresh slot. The SQLite
// pointer, receipt and cursor all become visible in the same commit. A rollback
// can leave an unreachable slot that the next writer can safely reuse.
fn write_model(
    c: &Transaction,
    path: Option<&Path>,
    promotion: RegisterPromotionMode,
    ns: &str,
    m: &ModelV1,
    prior: Option<u64>,
) -> StoreResult<()> {
    let payload = blob(&m.payload_hex)?;
    let receipt = arena::receipt(m.last_request.as_deref())?;
    schema::intern(c, ns)?;
    let (config, bits, old, slot): (Value, u32, u64, Option<u64>) = if prior.is_none() {
        let spec = m.specification.as_ref().ok_or_else(conflict)?;
        let initial = theory::create_model_state("register", spec)?;
        c.execute("INSERT INTO finite_models(namespace_id,name,family,spec_hash,config,bits,payload,version,last_request)
            VALUES((SELECT id FROM namespaces WHERE name=?),?,'register',?,?,?,?,?,?)",params![ns,m.name,json_digest(&json!(["register",spec]))?,canonical_json(&initial.config)?,m.bits,payload,m.version,m.last_request])?;
        (initial.config, initial.bits, m.version, None)
    } else {
        let (cfg, bits, v, slot): (String, u32, u64, Option<u64>) = c.query_row(
            "SELECT config,bits,version,slot_index
            FROM finite_models
            WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND name=? AND family='register'",
            params![ns, m.name],
            |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)),
        )?;
        (serde_json::from_str(&cfg)?, bits, v, slot)
    };
    if prior.is_some_and(|p| p >= m.version) || bits != m.bits {
        return Err(conflict());
    }
    ModelState::from_parts("register", config, bits, &payload, m.version)?;
    let use_arena = slot.is_some()
        || (promotion == RegisterPromotionMode::Auto
            && path.is_some()
            && arena_supported()
            && bits <= 256);
    let next_slot = if use_arena {
        arena::ensure_supported()?;
        let path = path.ok_or_else(conflict)?;
        let high: Option<u64> = c.query_row(
            "SELECT max(slot_index) FROM finite_models WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?)",
            [ns],
            |r| r.get(0),
        )?;
        let index = match high {
            Some(i) => i.checked_add(1).ok_or_else(conflict)?,
            None => 0,
        };
        let dir = SidecarDir::open(path, high.is_none())?;
        let lock = ExclusiveFile::lock(dir.file(&arena::filename(ns), true, high.is_none())?)?;
        let actual = if let Some(i) = slot {
            arena::read_locked(lock.file(), i, bits)?.slot.generation
        } else {
            old
        };
        if prior.is_some_and(|p| p != actual) {
            return Err(conflict());
        }
        let off = index
            .checked_mul(arena::RECORD_SIZE as u64)
            .filter(|o| {
                *o < i64::MAX as u64 - 127 && lock.file().metadata().is_ok_and(|m| m.len() >= *o)
            })
            .ok_or_else(conflict)?;
        let mut record = [0; arena::RECORD_SIZE];
        record[..arena::HALF_SIZE].copy_from_slice(&arena::encode(
            bits,
            &arena::Slot {
                generation: m.version,
                payload: payload.clone(),
                receipt,
            },
        )?);
        write_all_at(lock.file(), off, &record)?;
        lock.file().sync_data()?;
        dir.sync()?;
        Some(index)
    } else {
        if prior.is_some_and(|p| p != old) {
            return Err(conflict());
        }
        None
    };
    if let Some(index) = next_slot {
        c.execute(
            "UPDATE finite_models SET slot_index=? WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND name=?",
            params![index, ns, m.name],
        )?;
    } else {
        c.execute(
            "UPDATE finite_models SET version=?,payload=?,last_request=?
            WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND name=?",
            params![m.version, payload, m.last_request, ns, m.name],
        )?;
    }
    put(
        c,
        ns,
        &format!("model/{}", m.name),
        &json!({"version":m.version,"last_request":m.last_request}),
    )
}
fn save_receipt(c: &Connection, ns: &str, r: &ReceiptV1, digest: &str) -> StoreResult<()> {
    let id = format!("op/{}", r.operation_id);
    let position = format!("position/{}", r.position);
    if get(c, ns, &id)?.is_some() || get(c, ns, &position)?.is_some() {
        return Err(conflict());
    }
    put(c, ns, &id, &json!(r))?;
    put(c, ns, &position, &json!(digest))
}
impl Store {
    pub fn install_checkpoint_v1(&mut self, cp: &CheckpointV1) -> StoreResult<()> {
        self.writable()?;
        let ns = &self.namespace;
        if &cp.space != ns || cp.position < 0 || cp.lineage.is_empty() {
            return Err(conflict());
        }
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        if get(&tx, ns, "cursor")?.is_some() || events::namespace_state(&tx, ns)?.revision != -1 {
            return Err(conflict());
        }
        for source in &cp.sources {
            insert_fact(
                &tx,
                ns,
                source,
                source.supersedes,
                &json_digest(&json!(source))?,
                None,
            )?
        }
        if evidence_revision(&tx, ns)? != cp.evidence_revision {
            return Err(conflict());
        }
        for r in &cp.receipts {
            if r.space != cp.space || r.lineage != cp.lineage || r.position > cp.position {
                return Err(conflict());
            }
            save_receipt(&tx, ns, r, &json_digest(&json!(r))?)?;
        }
        write_model(
            &tx,
            self.path.as_deref(),
            self.promotion,
            ns,
            &cp.model,
            None,
        )?;
        put(
            &tx,
            ns,
            "cursor",
            &json!({"lineage":cp.lineage,"position":cp.position,"evidence_revision":cp.evidence_revision}),
        )?;
        tx.commit()?;
        Ok(())
    }
    pub fn apply_effect_v1(&mut self, b: &BatchV1) -> StoreResult<ReceiptV1> {
        self.writable()?;
        let ns = &self.namespace;
        let tx = self
            .conn
            .transaction_with_behavior(TransactionBehavior::Immediate)?;
        let cursor = get(&tx, ns, "cursor")?.ok_or_else(conflict)?;
        let r = &b.receipt;
        if &r.space != ns
            || cursor["lineage"] != r.lineage
            || r.position != b.position
            || b.previous.checked_add(1) != Some(b.position)
            || r.operation_id.is_empty()
            || r.fingerprint.len() != 64
            || !r.fingerprint.bytes().all(|b| b.is_ascii_hexdigit())
        {
            return Err(conflict());
        }
        let digest = json_digest(&json!(b))?;
        if let Some(prior) = get(&tx, ns, &format!("position/{}", b.position))? {
            if prior != digest || get(&tx, ns, &format!("op/{}", r.operation_id))? != Some(json!(r))
            {
                return Err(conflict());
            }
            if let EffectV1::SetModelState { state, .. } = &b.effect {
                crate::storage::models::read(&tx, self.path.as_deref(), ns, &state.name)?;
            }
            return Ok(r.clone());
        }
        if cursor["position"] != b.previous {
            return Err(conflict());
        }
        save_receipt(&tx, ns, r, &digest)?;
        match &b.effect {
            EffectV1::AssignNewCurrentFact {
                source,
                prior_current,
            } => {
                if r.source_id != Some(source.id) || r.model.is_some() || r.model_version.is_some()
                {
                    return Err(conflict());
                }
                insert_fact(
                    &tx,
                    ns,
                    source,
                    *prior_current,
                    &r.fingerprint,
                    Some(&r.operation_id),
                )?;
            }
            EffectV1::SetModelState {
                prior_model_version,
                state,
            } => {
                if r.model.as_ref() != Some(&state.name)
                    || r.model_version != Some(state.version)
                    || r.source_id.is_some()
                {
                    return Err(conflict());
                }
                write_model(
                    &tx,
                    self.path.as_deref(),
                    self.promotion,
                    ns,
                    state,
                    Some(*prior_model_version),
                )?;
            }
            EffectV1::EditSource {
                id,
                seq,
                prior_source_version,
                source_version,
                text,
                invalidate_pins_including_seq,
            } => {
                if r.source_id != Some(*id) || r.model.is_some() || r.model_version.is_some() {
                    return Err(conflict());
                }
                edit(
                    &tx,
                    ns,
                    *id,
                    *seq,
                    (*prior_source_version, *source_version),
                    Some(text),
                    *invalidate_pins_including_seq,
                )?;
            }
            EffectV1::RedactSource {
                id,
                seq,
                prior_source_version,
                source_version,
                invalidate_pins_including_seq,
            } => {
                if r.source_id != Some(*id) || r.model.is_some() || r.model_version.is_some() {
                    return Err(conflict());
                }
                edit(
                    &tx,
                    ns,
                    *id,
                    *seq,
                    (*prior_source_version, *source_version),
                    None,
                    *invalidate_pins_including_seq,
                )?;
            }
        }
        if evidence_revision(&tx, ns)? != r.evidence_revision {
            return Err(conflict());
        }
        put(
            &tx,
            ns,
            "cursor",
            &json!({"lineage":r.lineage,"position":b.position,"evidence_revision":r.evidence_revision}),
        )?;
        tx.commit()?;
        Ok(r.clone())
    }
    /// Resolve the normalized payload from its active location and check the full
    /// admitted retry identity against the bytes retained by that backend.
    pub fn effect_model(&self, name: &str) -> StoreResult<Value> {
        let tx = self.conn.unchecked_transaction()?;
        let meta = get(&tx, &self.namespace, &format!("model/{name}"))?.ok_or_else(conflict)?;
        let row = crate::storage::models::read(&tx, self.path(), &self.namespace, name)?;
        let full = meta["last_request"].as_str();
        if meta["version"] != row.version {
            return Err(conflict());
        }
        if let Some(slot) = row.slot_index {
            let current = arena::read(
                self.path().ok_or_else(conflict)?,
                &self.namespace,
                slot,
                row.bits,
            )?
            .slot;
            if current.generation != row.version
                || current.payload != row.payload
                || current.receipt != arena::receipt(full)?
            {
                return Err(conflict());
            }
        } else if row.last_request.as_deref() != full {
            return Err(conflict());
        }
        Ok(json!({
            "name":name,
            "version": row.version,
            "payload_hex": hex::encode(&row.payload),
            "bits": row.bits,
            "last_request": full
        }))
    }
    pub fn effect_cursor(&self) -> StoreResult<Option<Value>> {
        get(&self.conn, &self.namespace, "cursor")
    }
    pub fn operation_receipt(&self, id: &str) -> StoreResult<Option<ReceiptV1>> {
        get(&self.conn, &self.namespace, &format!("op/{id}"))?
            .map(serde_json::from_value)
            .transpose()
            .map_err(Into::into)
    }
    pub fn expand_citation(
        &self,
        id: i64,
        version: u64,
        start: usize,
        end: usize,
    ) -> StoreResult<Vec<u8>> {
        let tx = self.conn.unchecked_transaction()?;
        let meta = get(&tx, &self.namespace, &format!("source/{id}"))?.ok_or_else(conflict)?;
        if meta["version"] != version || meta["redacted"] == true {
            return Err(conflict());
        }
        let row = events::event_at(
            &tx,
            &self.namespace,
            meta["seq"].as_i64().ok_or_else(conflict)?,
        )?;
        if row.id != id
            || row.kind == "redacted"
            || meta["content_sha256"] != sha256_hex(row.text.as_bytes())
        {
            return Err(conflict());
        }
        row.text
            .as_bytes()
            .get(start..end)
            .map(<[u8]>::to_vec)
            .ok_or_else(|| StoreError::invalid("citation span is out of range"))
    }
}
