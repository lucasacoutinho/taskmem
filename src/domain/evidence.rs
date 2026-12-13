use crate::domain::error::{StoreError, StoreResult};
use serde::{Deserialize, Serialize};

pub const APPLICATION_ID: i32 = 0x544D454D;
pub const SCHEMA_VERSION: i32 = 5;
/// Schema version of a database that also holds ephemeral coordination leases. A version-5
/// database moves to it on its first lease write, so files that never use leases stay readable by
/// earlier TaskMem releases.
pub const COORDINATION_SCHEMA_VERSION: i32 = 6;
pub const DIMENSION: usize = 128;
pub const MAX_TEXT_CHARS: usize = 64_000;
pub const MAX_SUMMARY_CHARS: usize = 4_000;
pub const MAX_KEY_CHARS: usize = 500;
pub const MAX_NAMESPACE_CHARS: usize = 200;
pub const MAX_QUERY_ITEMS: usize = 128;
pub const MAX_READS: usize = 128;
pub const DEMAND_WINDOW: usize = 32;
pub const REDACTED_KIND: &str = "redacted";
pub const REDACTED_TEXT: &str = "[redacted by user]";
pub const EMPTY_GUIDANCE: &str = "This project's memory is empty. Before you finish this task, save its durable decision, root cause, result or handoff with note, or a named current value with fact, so the next session starts with context.";

pub const EVIDENCE_CONTRACT_NAME: &str = "taskmem.keyed-facts.v1";
pub const EVIDENCE_CONTRACT_SEMANTICS: &str =
    "Closed-world recorded keyed facts; exact case-sensitive text equality.";
pub const EVIDENCE_CONTRACT_REVISION_SEMANTICS: &str =
    "Namespace admission sequence plus destructive fact edits; affected historical pins expire.";
pub const EVIDENCE_CONTRACT_SCOPE: &str =
    "Stored claims only; no semantic interpretation or external-world truth guarantee.";
pub const EVIDENCE_READ_MODEL: &str = "One logical authoritative key probe per distinct inspected key, including absence; repeated-key claims reuse the result. Excludes revision metadata, initialization, index construction, returned bytes, physical I/O, and CPU time.";

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Namespace(String);

impl Namespace {
    pub fn parse(value: &str) -> StoreResult<Self> {
        validate_text(value, "namespace", MAX_NAMESPACE_CHARS)?;
        Ok(Self(value.to_owned()))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

pub fn validate_text(value: &str, name: &str, max_chars: usize) -> StoreResult<()> {
    if value.trim().is_empty() || value.chars().count() > max_chars || value.contains('\0') {
        return Err(StoreError::invalid(format!(
            "{name} must be nonempty text up to {max_chars} characters, without NUL"
        )));
    }
    Ok(())
}

pub fn validate_key(value: &str) -> StoreResult<()> {
    if value.trim().is_empty() || value.chars().count() > MAX_KEY_CHARS || value.contains('\0') {
        return Err(StoreError::invalid(format!(
            "Each key must be nonempty text up to {MAX_KEY_CHARS} characters, without NUL"
        )));
    }
    Ok(())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct SourceId(pub i64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct Revision(pub i64);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReadBudget(pub usize);

impl ReadBudget {
    pub fn new(max_reads: usize) -> StoreResult<Self> {
        if !taskmem_scalar::read_budget_allowed(max_reads as u64) {
            return Err(StoreError::invalid(format!(
                "max_reads must be an integer between 0 and {MAX_READS}"
            )));
        }
        Ok(Self(max_reads))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EventKind {
    Note,
    Fact,
    Decision,
    Error,
    Observation,
    Procedure,
    Redacted,
}

impl EventKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Note => "note",
            Self::Fact => "fact",
            Self::Decision => "decision",
            Self::Error => "error",
            Self::Observation => "observation",
            Self::Procedure => "procedure",
            Self::Redacted => REDACTED_KIND,
        }
    }

    pub fn parse_admissible(s: &str) -> StoreResult<Self> {
        match s {
            "note" => Ok(Self::Note),
            "fact" => Ok(Self::Fact),
            "decision" => Ok(Self::Decision),
            "error" => Ok(Self::Error),
            "observation" => Ok(Self::Observation),
            "procedure" => Ok(Self::Procedure),
            _ => Err(StoreError::invalid(format!("Unsupported event kind: {s}"))),
        }
    }

    pub fn parse_stored(s: &str) -> StoreResult<Self> {
        if s == REDACTED_KIND {
            return Ok(Self::Redacted);
        }
        Self::parse_admissible(s)
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct EventRecord {
    pub id: i64,
    pub namespace: String,
    pub seq: i64,
    pub text: String,
    pub kind: String,
    pub fact_key: Option<String>,
    pub source: Option<String>,
    pub tags: Vec<String>,
    pub pinned: bool,
    pub event_time: f64,
    pub created_at: f64,
    pub supersedes: Option<i64>,
    pub idempotency_key: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WriteReceipt {
    pub id: i64,
    pub seq: i64,
    pub namespace: String,
    pub kind: String,
    pub key: Option<String>,
    pub duplicate: bool,
    pub supersedes: Option<i64>,
    pub merge_due: bool,
    pub pending_merges: usize,
    pub revision: i64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Claim {
    Equals { key: String, equals: String },
    Exists { key: String, exists: bool },
}

impl Claim {
    pub fn key(&self) -> &str {
        match self {
            Self::Equals { key, .. } | Self::Exists { key, .. } => key,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProbeOutcome {
    pub key: String,
    pub exists: bool,
    pub value: Option<String>,
    pub source_id: Option<i64>,
    pub source_seq: Option<i64>,
    pub source: Option<String>,
    pub certificate: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LookupResult {
    pub namespace: String,
    pub revision: i64,
    pub latest_revision: i64,
    pub max_reads: usize,
    pub reads_used: usize,
    pub status: String,
    pub results: Vec<serde_json::Value>,
    pub contract: serde_json::Value,
    pub read_model: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ClaimOutcome {
    pub claim: serde_json::Value,
    pub status: String,
    pub verified: Option<bool>,
    pub actual: Option<serde_json::Value>,
    pub evidence: Option<ProbeOutcome>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifyResult {
    pub namespace: String,
    pub revision: i64,
    pub latest_revision: i64,
    pub max_reads: usize,
    pub reads_used: usize,
    pub status: String,
    pub all_verified: Option<bool>,
    pub results: Vec<ClaimOutcome>,
    pub contract: serde_json::Value,
    pub read_model: String,
}
