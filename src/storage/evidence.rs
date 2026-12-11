use crate::domain::{
    Claim, ProbeOutcome, ReadBudget, Revision, StoreError, StoreResult, evidence::*,
};
use crate::storage::events::namespace_state;
use rusqlite::{Connection, OptionalExtension, Transaction, params};
use serde::Serialize;
use std::collections::{BTreeMap, HashSet};

pub const CURRENT_FACT_SQL: &str = "SELECT e.id, e.seq, e.text, e.source
    FROM facts f CROSS JOIN events e ON e.id=f.event_id
    WHERE f.namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND f.fact_key=?2 AND e.namespace_id=f.namespace_id AND e.kind='fact' AND e.fact_key=?2";
const HISTORICAL_SQL: &str = "SELECT e.id, e.seq, e.text, e.source
    FROM events e
    WHERE e.namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND e.kind='fact' AND e.fact_key=?2 AND e.seq<=?3 AND NOT EXISTS(SELECT 1
    FROM events n
    WHERE n.namespace_id=e.namespace_id AND n.supersedes=e.id AND n.seq<=?3)
    ORDER BY e.seq DESC LIMIT 1";

#[derive(Debug, Serialize)]
pub struct QueryInfo {
    pub namespace: String,
    pub revision: i64,
    pub latest_revision: i64,
    pub source_seq_limit: i64,
    pub max_reads: usize,
    pub reads_used: usize,
    pub contract: serde_json::Value,
    pub read_model: &'static str,
}
pub struct ReadView<'a> {
    tx: Transaction<'a>,
    ns: String,
    limit: i64,
    revision: i64,
    latest: i64,
}
impl<'a> ReadView<'a> {
    pub fn open(c: &'a mut Connection, ns: &str, revision: Option<Revision>) -> StoreResult<Self> {
        let tx = c.transaction()?;
        let edit_count = |before: i64| -> rusqlite::Result<i64> {
            Ok(tx
                .query_row(
                    "SELECT edit_count
                FROM fact_edits
                WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND revision<=?
                ORDER BY revision DESC LIMIT 1",
                    params![ns, before],
                    |r| r.get(0),
                )
                .optional()?
                .unwrap_or(0))
        };
        let latest = namespace_state(&tx, ns)?
            .revision
            .checked_add(edit_count(i64::MAX)?)
            .ok_or_else(|| StoreError::record("revision overflow"))?;
        let chosen = revision.map_or(latest, |r| r.0);
        match taskmem_scalar::revision_pin_status(chosen, latest, false) {
            taskmem_scalar::REV_INVALID_BELOW_EMPTY => {
                return Err(StoreError::invalid("revision is below -1"));
            }
            taskmem_scalar::REV_STALE_FUTURE => {
                return Err(StoreError::stale_revision(
                    "revision is newer than the source revision in this namespace",
                ));
            }
            _ => {}
        }
        let edits_at_chosen = edit_count(chosen)?;
        if !taskmem_scalar::revision_source_limit_valid(chosen, edits_at_chosen) {
            return Err(StoreError::record("invalid edit count"));
        }
        let limit = chosen - edits_at_chosen;
        let invalidated:bool=tx.query_row("SELECT EXISTS(SELECT 1 FROM fact_edits WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND revision>? AND source_seq<=?)",params![ns,chosen,limit],|r|r.get(0))?;
        if taskmem_scalar::revision_pin_status(chosen, latest, invalidated)
            == taskmem_scalar::REV_STALE_EDITED
        {
            return Err(StoreError::stale_revision(
                "revision invalidated by in-place fact edit; request the current revision",
            ));
        }
        Ok(Self {
            tx,
            ns: ns.into(),
            limit,
            revision: chosen,
            latest,
        })
    }
    fn info(&self, budget: ReadBudget, used: usize) -> QueryInfo {
        QueryInfo {
            namespace: self.ns.clone(),
            revision: self.revision,
            latest_revision: self.latest,
            source_seq_limit: self.limit,
            max_reads: budget.0,
            reads_used: used,
            read_model: EVIDENCE_READ_MODEL,
            contract: serde_json::json!({"name":EVIDENCE_CONTRACT_NAME,"semantics":EVIDENCE_CONTRACT_SEMANTICS,"revision_semantics":EVIDENCE_CONTRACT_REVISION_SEMANTICS,"scope":EVIDENCE_CONTRACT_SCOPE}),
        }
    }
    pub fn probe(&self, key: &str) -> StoreResult<ProbeOutcome> {
        validate_key(key)?;
        let read = |r: &rusqlite::Row| {
            Ok((
                r.get::<_, i64>(0)?,
                r.get::<_, i64>(1)?,
                r.get::<_, String>(2)?,
                r.get::<_, Option<String>>(3)?,
            ))
        };
        let row = if self.revision == self.latest {
            self.tx
                .query_row(CURRENT_FACT_SQL, params![self.ns, key], read)
                .optional()?
        } else {
            self.tx
                .query_row(HISTORICAL_SQL, params![self.ns, key, self.limit], read)
                .optional()?
        };
        Ok(match row {
            Some((id, seq, value, source)) => ProbeOutcome {
                key: key.into(),
                exists: true,
                value: Some(value),
                source_id: Some(id),
                source_seq: Some(seq),
                source,
                certificate: "latest_fact_at_revision".into(),
            },
            None => ProbeOutcome {
                key: key.into(),
                exists: false,
                value: None,
                source_id: None,
                source_seq: None,
                source: None,
                certificate: "no_fact_at_revision".into(),
            },
        })
    }
    pub fn lookup(&self, keys: &[String], budget: ReadBudget) -> StoreResult<Lookup> {
        ReadBudget::new(budget.0)?;
        if keys.len() > MAX_QUERY_ITEMS {
            return Err(StoreError::invalid("too many keys"));
        }
        for key in keys {
            validate_key(key)?;
        }
        let (probed_keys, unresolved_keys, complete) =
            taskmem_core::evidence::plan_lookup_keys(keys, budget.0);
        let mut evidence = Vec::with_capacity(probed_keys.len());
        let mut answer = BTreeMap::new();
        for key in probed_keys {
            let result = self.probe(&key)?;
            answer.insert(key, result.value.clone());
            evidence.push(result);
        }
        Ok(Lookup {
            info: self.info(budget, evidence.len()),
            status: if complete { "complete" } else { "partial" },
            answer: complete.then_some(answer),
            evidence,
            unresolved_keys,
            reason: if complete {
                "complete_lookup"
            } else {
                "budget_exhausted"
            },
        })
    }
    pub fn verify(&self, claims: &[Claim], budget: ReadBudget) -> StoreResult<Verification> {
        ReadBudget::new(budget.0)?;
        if claims.len() > MAX_QUERY_ITEMS {
            return Err(StoreError::invalid("too many claims"));
        }
        for claim in claims {
            validate_key(claim.key())?;
            if let Claim::Equals { equals, .. } = claim
                && (equals.chars().count() > MAX_TEXT_CHARS || equals.contains('\0'))
            {
                return Err(StoreError::invalid("invalid equals text"));
            }
        }
        let mut evidence: Vec<ProbeOutcome> = Vec::new();
        let mut answer = Some(true);
        let mut checks = Vec::new();
        for (i, claim) in claims.iter().enumerate() {
            let key = claim.key();
            let item = if let Some(pos) = evidence.iter().position(|p| p.key == key) {
                &evidence[pos]
            } else {
                if evidence.len() == budget.0 {
                    answer = None;
                    break;
                }
                evidence.push(self.probe(key)?);
                evidence.last().unwrap()
            };
            let matched = match claim {
                Claim::Equals { equals, .. } => item.value.as_ref() == Some(equals),
                Claim::Exists { exists, .. } => item.exists == *exists,
            };
            checks.push(Check {
                claim_index: i,
                claim: claim.clone(),
                matched,
            });
            if !matched {
                answer = Some(false);
                break;
            }
        }
        let unchecked_claim_indices = (checks.len()..claims.len()).collect::<Vec<_>>();
        let mut unresolved_keys = Vec::new();
        if answer.is_none() {
            let mut seen: HashSet<&str> = evidence.iter().map(|p| p.key.as_str()).collect();
            for &i in &unchecked_claim_indices {
                if seen.insert(claims[i].key()) {
                    unresolved_keys.push(claims[i].key().to_owned());
                }
            }
        }
        Ok(Verification {
            info: self.info(budget, evidence.len()),
            status: if answer.is_some() {
                "verified"
            } else {
                "unresolved"
            },
            answer,
            reason: match answer {
                Some(true) => "all_claims_verified",
                Some(false) => "counterexample",
                None => "budget_exhausted",
            },
            checks,
            evidence,
            unchecked_claim_indices,
            unresolved_keys,
        })
    }
}
#[derive(Debug, Serialize)]
pub struct Lookup {
    #[serde(flatten)]
    pub info: QueryInfo,
    pub status: &'static str,
    pub reason: &'static str,
    pub answer: Option<BTreeMap<String, Option<String>>>,
    pub evidence: Vec<ProbeOutcome>,
    pub unresolved_keys: Vec<String>,
}
#[derive(Debug, Serialize)]
pub struct Check {
    pub claim_index: usize,
    pub claim: Claim,
    pub matched: bool,
}
#[derive(Debug, Serialize)]
pub struct Verification {
    #[serde(flatten)]
    pub info: QueryInfo,
    pub status: &'static str,
    pub reason: &'static str,
    pub answer: Option<bool>,
    pub evidence: Vec<ProbeOutcome>,
    pub checks: Vec<Check>,
    pub unchecked_claim_indices: Vec<usize>,
    pub unresolved_keys: Vec<String>,
}
