//! Live coordination operations on a [`Store`]: conditional facts, the change cursor, fenced
//! leases and drop with handoff.
use super::store::{Store, event_json, project_event};
use crate::{
    domain::{EventKind, StoreError, StoreResult, evidence::validate_text},
    storage::{
        coordination::{self as storage, Change, ChangeQuery, Lease},
        events::{self, Admission, FactPrecondition, Note},
    },
};
use serde_json::{Value, json};

pub use crate::storage::coordination::{FACT_EVENT, NOTE_EVENT};

/// Provenance and content of a durable handoff note written by [`Store::drop_leases`].
#[derive(Debug, Clone, Default)]
pub struct Handoff {
    pub text: String,
    pub actor: Option<String>,
    pub session: Option<String>,
    pub source: Option<String>,
    pub idempotency_key: Option<String>,
}

impl Handoff {
    fn note(&self, holder: &str) -> StoreResult<Note> {
        let actor = self.actor.as_deref().unwrap_or(holder);
        let mut tags = vec!["handoff".to_owned()];
        for (label, value) in [("actor", Some(actor)), ("session", self.session.as_deref())] {
            if let Some(v) = value {
                validate_text(v, label, 90)?;
                tags.push(format!("{label}:{v}"));
            }
        }
        Ok(Note {
            text: self.text.clone(),
            kind: EventKind::Note,
            key: None,
            source: self.source.clone(),
            tags,
            pin: false,
            event_time: None,
            idempotency_key: self.idempotency_key.clone(),
        })
    }
}

fn receipt(conn: &rusqlite::Connection, note: &Note, a: &Admission) -> StoreResult<Value> {
    let event = if a.duplicate && note.idempotency_key.is_some() {
        event_json(conn, &a.event)?
    } else {
        project_event(&a.event, true)
    };
    Ok(json!({
        "id": a.event.id,
        "seq": a.event.seq,
        "event": event,
        "duplicate": a.duplicate,
        "merge_due": a.merge_due
    }))
}

/// The occurrence envelope shared by `changes` and the MCP Events adapter.
pub fn occurrence(change: &Change, data: Value) -> Value {
    json!({
        "event_id": change.event.id.to_string(),
        "name": change.name(),
        "timestamp": change.timestamp,
        "cursor": change.event.seq.to_string(),
        "data": data,
    })
}

/// The pointer-only payload of a change: identifiers without stored text.
pub fn pointer(change: &Change) -> Value {
    let e = &change.event;
    json!({
        "id": e.id,
        "seq": e.seq,
        "kind": e.kind,
        "key": e.fact_key,
        "active": change.active,
    })
}

impl Store {
    /// Admits `note` when `precondition` holds over the current fact for its key. The receipt
    /// matches [`Store::note`].
    pub fn note_if(
        &mut self,
        note: &Note,
        precondition: Option<FactPrecondition>,
    ) -> StoreResult<Value> {
        self.writable()?;
        let a = events::admit_conditional(
            &mut self.conn,
            &self.namespace,
            note,
            precondition,
            (self.clock)(),
        )?;
        receipt(&self.conn, note, &a)
    }

    /// Reads admitted events after `query.since_seq`. With `pointers_only`, each change carries
    /// identifiers instead of the stored event.
    pub fn changes(&mut self, query: &ChangeQuery, pointers_only: bool) -> StoreResult<Value> {
        let page = storage::changes(&mut self.conn, &self.namespace, query)?;
        let changes: Vec<Value> = page
            .changes
            .iter()
            .map(|c| {
                let data = if pointers_only {
                    pointer(c)
                } else {
                    project_event(&c.event, c.active)
                };
                occurrence(c, data)
            })
            .collect();
        Ok(json!({
            "namespace": self.namespace,
            "since_seq": query.since_seq,
            "changes": changes,
            "cursor": page.next_seq.to_string(),
            "next_since_seq": page.next_seq,
            "head_seq": page.head_seq,
            "source_revision": page.head_seq,
            "revision": page.revision,
            "state_version": page.state_version,
            "has_more": page.has_more,
            "truncated": page.truncated,
        }))
    }

    fn now_ms(&self) -> StoreResult<u64> {
        storage::clock_ms((self.clock)())
    }

    pub fn lease_acquire(
        &mut self,
        scope: &str,
        holder: &str,
        ttl_secs: f64,
        metadata: Option<&Value>,
    ) -> StoreResult<Value> {
        self.writable()?;
        let ttl = storage::ttl_ms(ttl_secs)?;
        let now = self.now_ms()?;
        let out = storage::acquire(
            &mut self.conn,
            &self.namespace,
            scope,
            holder,
            ttl,
            metadata,
            now,
        )?;
        let mut v = serde_json::to_value(out)?;
        v["now_ms"] = now.into();
        Ok(v)
    }

    pub fn lease_renew(
        &mut self,
        scope: &str,
        holder: &str,
        epoch: u64,
        ttl_secs: f64,
    ) -> StoreResult<Value> {
        self.writable()?;
        let ttl = storage::ttl_ms(ttl_secs)?;
        let now = self.now_ms()?;
        let lease = storage::renew(
            &mut self.conn,
            &self.namespace,
            scope,
            holder,
            epoch,
            ttl,
            now,
        )?;
        Ok(json!({"renewed": true, "lease": lease, "now_ms": now}))
    }

    pub fn lease_release(&mut self, scope: &str, holder: &str, epoch: u64) -> StoreResult<Value> {
        self.writable()?;
        let now = self.now_ms()?;
        let released =
            storage::release(&mut self.conn, &self.namespace, scope, holder, epoch, now)?;
        Ok(json!({"released": released, "scope": scope, "epoch": epoch}))
    }

    pub fn lease_status(
        &self,
        scope: Option<&str>,
        holder: Option<&str>,
        include_expired: bool,
    ) -> StoreResult<Value> {
        let now = self.now_ms()?;
        let leases: Vec<Lease> = storage::leases(
            &self.conn,
            &self.namespace,
            scope,
            holder,
            include_expired,
            now,
        )?;
        Ok(json!({"leases": leases, "now_ms": now}))
    }

    /// Releases every lease `holder` has and, when `handoff` is given, appends a `handoff`-tagged
    /// note with actor and session tags, in one transaction.
    pub fn drop_leases(&mut self, holder: &str, handoff: Option<&Handoff>) -> StoreResult<Value> {
        self.writable()?;
        let note = handoff.map(|h| h.note(holder)).transpose()?;
        if note.as_ref().is_some_and(|n| n.text.is_empty()) {
            return Err(StoreError::invalid("handoff text must not be empty"));
        }
        let out = storage::drop_holder(
            &mut self.conn,
            &self.namespace,
            holder,
            note.as_ref(),
            (self.clock)(),
        )?;
        let handoff = match (&note, &out.handoff) {
            (Some(n), Some(a)) => receipt(&self.conn, n, a)?,
            _ => Value::Null,
        };
        Ok(json!({"holder": holder, "released": out.released, "handoff": handoff}))
    }
}
