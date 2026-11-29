use super::Store;
use crate::{
    domain::{ModelRecord, StoreError, StoreResult, evidence::validate_text},
    features::digest::json_digest,
    math::theory::{self, ModelState},
    storage::models,
};
use serde_json::{Value, json};

pub(crate) fn persistent_family(family: &str) -> bool {
    matches!(family, "register" | "machine" | "temporal")
}

fn state(row: &ModelRecord) -> StoreResult<ModelState> {
    ModelState::from_parts(
        &row.family,
        row.config.clone(),
        row.bits,
        &row.payload,
        row.version,
    )
}
pub(crate) fn list(
    c: &rusqlite::Connection,
    path: Option<&std::path::Path>,
    ns: &str,
    limit: u32,
    after: &str,
) -> StoreResult<Value> {
    if !(1..=128).contains(&limit) {
        return Err(StoreError::invalid("limit must be 1 to 128"));
    }
    if !after.is_empty() {
        validate_text(after, "after", 160)?
    }
    let rows = models::list(c, path, ns, after, limit)?;
    let next = if rows.len() == limit as usize {
        let last = &rows[rows.len() - 1].name;
        c.query_row(
            "SELECT EXISTS(SELECT 1 FROM finite_models WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND name>?)",
            rusqlite::params![ns, last],
            |r| r.get::<_, bool>(0),
        )?
        .then_some(last)
    } else {
        None
    };
    Ok(
        json!({"models":rows.iter().map(|r|json!({"name":r.name,"family":r.family,"payload_bits":r.bits,"version":r.version})).collect::<Vec<_>>(),"next_after":next}),
    )
}

impl Store {
    pub fn model_list(&self, limit: u32, after: &str) -> StoreResult<Value> {
        let tx = self.conn.unchecked_transaction()?;
        list(&tx, self.path(), self.namespace(), limit, after)
    }
    pub fn model_create(
        &mut self,
        name: &str,
        family: &str,
        specification: &Value,
    ) -> StoreResult<Value> {
        self.writable()?;
        validate_text(name, "name", 160)?;
        if !persistent_family(family) {
            return Err(StoreError::invalid(
                "persistent families are register, machine and temporal",
            ));
        }
        let initial = theory::create_model_state(family, specification)?;
        let row = ModelRecord {
            namespace: self.namespace.clone(),
            name: name.into(),
            family: family.into(),
            spec_hash: json_digest(&json!([family, specification]))?,
            config: initial.config,
            bits: initial.bits,
            payload: initial.payload.as_bytes().to_vec(),
            version: 0,
            last_request: None,
            slot_index: None,
        };
        let (row, created) =
            models::create(&mut self.conn, self.path.as_deref(), self.promotion, &row)?;
        let mut out = state(&row)?.inspect();
        out["name"] = name.into();
        out["created"] = created.into();
        Ok(out)
    }
    pub fn model_read(&self, name: &str, query: Option<&Value>) -> StoreResult<Value> {
        validate_text(name, "name", 160)?;
        let tx = self.conn.unchecked_transaction()?;
        let row = models::read(&tx, self.path(), &self.namespace, name)?;
        let mut out = theory::read_model_state(&state(&row)?, query)?;
        out["name"] = name.into();
        Ok(out)
    }
    pub fn model_advance(
        &mut self,
        name: &str,
        expected_version: u64,
        event: &Value,
    ) -> StoreResult<Value> {
        self.advance(name, expected_version, std::slice::from_ref(event), false)
    }
    pub fn model_advance_batch(
        &mut self,
        name: &str,
        expected_version: u64,
        events: &[Value],
    ) -> StoreResult<Value> {
        self.advance(name, expected_version, events, true)
    }
    fn advance(
        &mut self,
        name: &str,
        expected: u64,
        events: &[Value],
        batch: bool,
    ) -> StoreResult<Value> {
        self.writable()?;
        validate_text(name, "name", 160)?;
        if !(1..=theory::MAX_EVENTS).contains(&events.len()) {
            return Err(StoreError::invalid(
                "events must be a list of 1 to 100000 events",
            ));
        }
        let hash = json_digest(&if batch {
            json!(["batch", expected, events])
        } else {
            json!([expected, events[0]])
        })?;
        let (row, duplicate) = models::advance(
            &mut self.conn,
            self.path.as_deref(),
            self.promotion,
            &self.namespace,
            name,
            expected,
            events.len() as u64,
            &hash,
            |r| {
                let mut s = state(r)?;
                theory::advance_model_state(&mut s, events)?;
                Ok(models::Transition {
                    bits: s.bits,
                    payload: s.payload.as_bytes().to_owned(),
                })
            },
        )?;
        let mut out = state(&row)?.inspect();
        out["name"] = name.into();
        out["duplicate"] = duplicate.into();
        if !duplicate {
            out["backend"] = theory::BACKEND.into()
        }
        Ok(out)
    }
}
