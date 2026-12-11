use super::Store;
use crate::{
    domain::{Claim, ReadBudget, Revision, StoreError, StoreResult, evidence::validate_key},
    storage::evidence::ReadView,
};
use rusqlite::{OptionalExtension, params};
use serde_json::{Value, json};

impl Store {
    pub fn read_fact(&self, key: &str, budget_chars: usize) -> StoreResult<Value> {
        validate_key(key)?;
        if budget_chars > 100_000 {
            return Err(StoreError::invalid("budget_chars exceeds 100000"));
        }
        let row=self.conn.query_row("SELECT e.seq,e.text,e.source,e.request_hash
            FROM facts f
            CROSS JOIN events e ON e.id=f.event_id
            WHERE f.namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND f.fact_key=?2 AND e.namespace_id=f.namespace_id AND e.kind='fact' AND e.fact_key=?2",params![self.namespace,key],|r|Ok((r.get::<_,i64>(0)?,r.get::<_,String>(1)?,r.get::<_,Option<String>>(2)?,r.get::<_,String>(3)?))).optional()?;
        let mut out = json!({
            "namespace":self.namespace,
            "key": key,
            "budget_chars": budget_chars,
            "scope": "current keyed facts in this SQLite read transaction",
            "chars": 0,
            "status": "absent"
        });
        if let Some((seq, text, source, hash)) = row {
            out["witness"] = json!({"seq":seq,"request_hash":hash});
            let chars = text.chars().count();
            match taskmem_scalar::read_fact_status(true, chars as u64, budget_chars as u64) {
                taskmem_scalar::READ_FACT_ABSTAIN => {
                    out["status"] = "abstain".into();
                    out["required_chars"] = chars.into()
                }
                taskmem_scalar::READ_FACT_PRESENT => {
                    out["status"] = "present".into();
                    out["text"] = text.into();
                    out["chars"] = chars.into();
                    out["source"] = source.into();
                }
                _ => {}
            }
        }
        Ok(out)
    }
    pub fn lookup(
        &mut self,
        keys: &[String],
        max_reads: usize,
        revision: Option<i64>,
    ) -> StoreResult<Value> {
        let budget = ReadBudget::new(max_reads)?;
        let view = ReadView::open(&mut self.conn, &self.namespace, revision.map(Revision))?;
        Ok(serde_json::to_value(view.lookup(keys, budget)?)?)
    }
    pub fn verify(
        &mut self,
        claims: &[Claim],
        max_reads: usize,
        revision: Option<i64>,
    ) -> StoreResult<Value> {
        let budget = ReadBudget::new(max_reads)?;
        let view = ReadView::open(&mut self.conn, &self.namespace, revision.map(Revision))?;
        Ok(serde_json::to_value(view.verify(claims, budget)?)?)
    }
}
