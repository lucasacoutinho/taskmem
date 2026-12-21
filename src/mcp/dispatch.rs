use crate::{
    domain::{Claim, EventKind, StoreError, StoreResult},
    harness::{
        attached::{self, ReaderConfig},
        profile,
    },
    math::theory,
    service::{
        Note, Store,
        coordination::Handoff,
        passive::{
            self, PassiveLabel, QuerySpec, RecallTrace, evidence_seqs, leaf_seqs,
            project_match_seqs,
        },
        recall::WAKE_RANK_LIMIT,
    },
    storage::{coordination::ChangeQuery, events::FactPrecondition},
};
use rmcp::model::{JsonObject, Tool};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
pub(super) struct WriteNote {
    text: String,
    kind: EventKind,
    key: Option<String>,
    source: Option<String>,
    tags: Option<Vec<String>>,
    pin: bool,
    event_time: Option<serde_json::Number>,
    idempotency_key: Option<String>,
    // Preconditions are honored in every tool mode and advertised with coordination.
    expected_seq: Option<i64>,
    expected_revision: Option<i64>,
    #[serde(default)]
    if_absent: bool,
}

impl WriteNote {
    fn precondition(&self) -> StoreResult<Option<FactPrecondition>> {
        let unsigned = |name: &str, value: i64| {
            u64::try_from(value)
                .map_err(|_| StoreError::invalid(format!("{name} must be a non-negative integer")))
        };
        match (self.if_absent, self.expected_seq, self.expected_revision) {
            (false, None, None) => Ok(None),
            (true, None, None) => Ok(Some(FactPrecondition::Absent)),
            (true, _, _) => Err(StoreError::invalid(
                "if_absent cannot be combined with expected_seq or expected_revision",
            )),
            (false, None, Some(_)) => Err(StoreError::invalid(
                "expected_revision requires expected_seq",
            )),
            (false, Some(seq), revision) => Ok(Some(FactPrecondition::Current {
                seq: unsigned("expected_seq", seq)?,
                revision: revision
                    .map(|r| unsigned("expected_revision", r))
                    .transpose()?,
            })),
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "name", content = "arguments", rename_all = "snake_case")]
pub(super) enum Call {
    Profile {
        repository: Option<String>,
    },
    ReadFact {
        key: String,
        budget_chars: usize,
    },
    ModelList {
        limit: u32,
        after: String,
    },
    ModelCreate {
        name: String,
        family: String,
        specification: Value,
    },
    ModelRead {
        name: String,
        query: Option<i64>,
    },
    ModelAdvance {
        name: String,
        expected_version: u64,
        event: Value,
    },
    ModelAdvanceBatch {
        name: String,
        expected_version: u64,
        events: Vec<Value>,
    },
    Note(WriteNote),
    Fact(WriteNote),
    Recall {
        query: String,
        limit: usize,
        budget_chars: usize,
        mode: String,
        include_superseded: bool,
        demand_decay: String,
        demand_context: String,
        thread_id: Option<String>,
    },
    Lookup {
        keys: Vec<String>,
        max_reads: usize,
        revision: Option<i64>,
    },
    Verify {
        claims: Vec<Value>,
        max_reads: usize,
        revision: Option<i64>,
    },
    TaskStatus {
        thread_id: String,
        query: String,
        limit: i64,
        budget_chars: i64,
    },
    ReadTaskSource {
        thread_id: String,
        item_id: String,
        offset: i64,
        budget_chars: i64,
    },
    RecordTaskCheck {
        thread_id: String,
        item_id: String,
        progress: String,
        blocker: Option<String>,
        next_check: Option<String>,
    },
    LearnRecall {
        query: String,
        relevant_seq: i64,
        observation_id: String,
        limit: usize,
        budget_chars: usize,
        include_superseded: bool,
        demand_decay: String,
        demand_context: String,
    },
    Wake {
        budget_chars: usize,
        query: Option<String>,
        repository: Option<String>,
        demand_decay: String,
        demand_context: String,
        thread_id: Option<String>,
    },
    Nap {
        limit: usize,
    },
    Merge {
        lo: i64,
        hi: i64,
        summary: String,
        expected_digest: Option<String>,
    },
    Zoom {
        lo: i64,
        hi: Option<i64>,
    },
    Consolidate {
        k: usize,
        seed: i64,
        epochs: usize,
    },
    Stats {},
    Changes {
        since_seq: i64,
        kinds: Option<Vec<String>>,
        keys: Option<Vec<String>>,
        limit: usize,
        pointers_only: bool,
    },
    LeaseAcquire {
        scope: String,
        holder: String,
        ttl_secs: f64,
        metadata: Option<Value>,
    },
    LeaseRenew {
        scope: String,
        holder: String,
        epoch: u64,
        ttl_secs: f64,
    },
    LeaseRelease {
        scope: String,
        holder: String,
        epoch: u64,
    },
    LeaseStatus {
        scope: Option<String>,
        holder: Option<String>,
        include_expired: bool,
    },
    LeaseDrop {
        holder: String,
        handoff: Option<String>,
        actor: Option<String>,
        session: Option<String>,
        source: Option<String>,
        idempotency_key: Option<String>,
    },
}

fn event(v: &Value) -> bool {
    v.is_string() || v.is_i64() || v.is_u64()
}

// FastMCP accepts JSON-encoded containers, and Pydantic accepts scalar coercions
// for ordinary integer/boolean fields. StrictInt fields and opaque events retain their wire type.
fn normalize(name: &str, schema: &Value, value: &mut Value) -> StoreResult<()> {
    if let Some(text) = value.as_str()
        && name != "event"
        && schema["type"] != "string"
        && let Ok(decoded) = serde_json::from_str::<Value>(text)
        && (decoded.is_array() || decoded.is_object() || decoded.is_null())
    {
        *value = decoded;
    }
    let nullable = schema["anyOf"]
        .as_array()
        .is_some_and(|variants| variants.iter().any(|v| v["type"] == "null"));
    if nullable && value.is_null() {
        return Ok(());
    }
    let ty = schema["type"]
        .as_str()
        .or_else(|| schema["anyOf"][0]["type"].as_str());
    match ty {
        Some("integer")
            if !matches!(
                name,
                "expected_version"
                    | "max_reads"
                    | "revision"
                    | "query"
                    | "event"
                    | "expected_seq"
                    | "expected_revision"
                    | "epoch"
            ) =>
        {
            if let Some(n) = value
                .as_bool()
                .map(i64::from)
                .or_else(|| value.as_str().and_then(|v| v.trim().parse().ok()))
            {
                *value = n.into();
            } else if value.is_f64()
                && let Some(float) = value.as_f64()
                && float.fract() == 0.0
                && float.abs() < i64::MAX as f64
            {
                *value = (float as i64).into();
            }
        }
        Some("boolean") if !value.is_boolean() => {
            let b = match value.as_str().unwrap_or("").to_ascii_lowercase().as_str() {
                "true" | "1" | "on" | "yes" | "y" | "t" => Some(true),
                "false" | "0" | "off" | "no" | "n" | "f" => Some(false),
                _ => match value.as_i64() {
                    Some(0) => Some(false),
                    Some(1) => Some(true),
                    _ => None,
                },
            };
            if let Some(b) = b {
                *value = b.into();
            }
        }
        Some("number") if value.is_string() => {
            if let Some(n) = value
                .as_str()
                .and_then(|s| s.trim().parse::<f64>().ok())
                .and_then(serde_json::Number::from_f64)
            {
                *value = Value::Number(n);
            }
        }
        Some("object") if !value.is_object() => {
            return Err(StoreError::invalid(format!("{name} must be an object")));
        }
        _ => {}
    }
    if let Some(choices) = schema["enum"].as_array()
        && !choices.contains(value)
    {
        if name == "kind" {
            let valid = choices.iter().filter_map(Value::as_str).collect::<Vec<_>>();
            return Err(StoreError::invalid(format!(
                "invalid kind; valid kinds are {}",
                valid.join(", ")
            )));
        }
        return Err(StoreError::invalid(format!("invalid {name}")));
    }
    Ok(())
}

fn arguments(tool: &Tool, mut arguments: JsonObject) -> StoreResult<JsonObject> {
    if tool.name == "fact"
        && !arguments.contains_key("text")
        && arguments.get("value").is_some_and(Value::is_string)
        && let Some(value) = arguments.remove("value")
    {
        arguments.insert("text".into(), value);
    }
    if tool.name == "note" && !arguments.contains_key("text") {
        for field in ["content", "body", "summary"] {
            if arguments.get(field).is_some_and(Value::is_string)
                && let Some(value) = arguments.remove(field)
            {
                arguments.insert("text".into(), value);
                break;
            }
        }
    }
    if tool.name == "lookup"
        && !arguments.contains_key("keys")
        && arguments.get("key").is_some_and(Value::is_string)
        && let Some(key) = arguments.remove("key")
    {
        arguments.insert("keys".into(), Value::Array(vec![key]));
    }
    if tool.name == "zoom" && !arguments.contains_key("lo") {
        if let Some(seq) = arguments.remove("seq") {
            arguments.insert("lo".into(), seq);
        } else if arguments.contains_key("id") {
            return Err(StoreError::invalid(
                "missing required argument: lo (zoom takes 0-based namespace sequence lo, not global event id)",
            ));
        }
    }
    let mut alias = None;
    if tool.name == "note"
        && let Some(kind) = arguments.get_mut("kind")
        && let Some(name) = kind.as_str()
    {
        let canonical = match name {
            "result" | "handoff" | "summary" | "correction" => Some("note"),
            "finding" | "discovery" => Some("observation"),
            "root_cause" | "root-cause" | "bug" | "issue" => Some("error"),
            _ => None,
        };
        if let Some(canonical) = canonical {
            alias = Some(kind.take());
            *kind = canonical.into();
        }
    }
    let properties = tool.input_schema["properties"]
        .as_object()
        .expect("tool properties");
    for (name, schema) in properties {
        if let Some(value) = arguments.get_mut(name) {
            normalize(name, schema, value)?;
        } else if let Some(default) = schema.get("default") {
            arguments.insert(name.clone(), default.clone());
        } else {
            return Err(StoreError::invalid(format!(
                "missing required argument: {name}"
            )));
        }
    }
    if tool.name == "fact" {
        arguments.insert("kind".into(), "fact".into());
    }
    if let Some(alias) = alias {
        let tags = arguments.entry("tags").or_insert(Value::Null);
        if tags.is_null() {
            *tags = json!([alias]);
        } else if let Some(tags) = tags.as_array_mut()
            && !tags.contains(&alias)
        {
            tags.push(alias);
        }
    }
    Ok(arguments)
}

fn claim(value: Value) -> StoreResult<Claim> {
    if !value.as_object().is_some_and(|m| {
        m.len() == 2
            && m.contains_key("key")
            && (m.contains_key("equals") || m.contains_key("exists"))
    }) {
        return Err(StoreError::invalid(
            "Each claim must contain exactly key and either equals or exists",
        ));
    }
    serde_json::from_value(value).map_err(|err| StoreError::invalid(err.to_string()))
}

pub(super) struct ToolResult {
    pub value: Value,
    pub passive: Vec<PassiveLabel>,
}

fn plain(result: StoreResult<Value>) -> StoreResult<ToolResult> {
    result.map(|value| ToolResult {
        value,
        passive: Vec::new(),
    })
}

fn compact_evidence(value: &mut Value) {
    let notice = match value["retrieval"]["method"].as_str() {
        Some("source_unavailable") => Some(attached::UNAVAILABLE),
        Some("thread_required") => Some(attached::SELECT_THREAD),
        _ => None,
    };
    let fields = value.as_object_mut().unwrap();
    fields.remove("text");
    if let Some(notice) = notice {
        fields.insert("notice".into(), notice.into());
    }
}

pub(super) fn execute(
    tool: &Tool,
    supplied: JsonObject,
    run: impl FnOnce(Call) -> StoreResult<ToolResult>,
) -> StoreResult<ToolResult> {
    let name = tool.name.as_ref();
    let arguments = arguments(tool, supplied)?;
    if name == "theory_catalog" {
        return plain(Ok(theory::catalog()));
    }
    if name == "theory_run" {
        #[derive(Deserialize)]
        struct TheoryRun {
            family: String,
            operation: String,
            arguments: Value,
        }
        let request: TheoryRun = serde_json::from_value(Value::Object(arguments))
            .map_err(|err| StoreError::invalid(err.to_string()))?;
        return plain(theory::run(
            &request.family,
            &request.operation,
            &request.arguments,
        ));
    }
    let call: Call = serde_json::from_value(json!({"name":name, "arguments":arguments}))
        .map_err(|err| StoreError::invalid(err.to_string()))?;
    run(call)
}

pub(super) fn run(
    call: Call,
    store: &mut Store,
    active: Option<&str>,
    trace: &RecallTrace,
) -> StoreResult<ToolResult> {
    let reader = ReaderConfig::from_env();
    match call {
        Call::Profile { repository } => plain(profile::profile(
            store.raw_conn(),
            store.profile_owner(),
            repository
                .as_deref()
                .filter(|s| !s.is_empty())
                .or(active.filter(|s| !s.is_empty()))
                .ok_or_else(|| {
                    StoreError::invalid("Supply the canonical repository ID for this workspace.")
                })?,
        )),
        Call::ReadFact { key, budget_chars } => plain(store.read_fact(&key, budget_chars)),
        Call::ModelList { limit, after } => plain(store.model_list(limit, &after)),
        Call::ModelCreate {
            name,
            family,
            specification,
        } => plain(store.model_create(&name, &family, &specification)),
        Call::ModelRead { name, query } => {
            plain(store.model_read(&name, query.map(Value::from).as_ref()))
        }
        Call::ModelAdvance {
            name,
            expected_version,
            event: input,
        } => {
            if !event(&input) {
                return Err(StoreError::invalid(
                    "event must be an integer or string accepted by the stored model",
                ));
            }
            plain(store.model_advance(&name, expected_version, &input))
        }
        Call::ModelAdvanceBatch {
            name,
            expected_version,
            events,
        } => {
            if !(1..=100000).contains(&events.len()) || !events.iter().all(event) {
                return Err(StoreError::invalid(
                    "events must contain 1 to 100000 integer or string events",
                ));
            }
            plain(store.model_advance_batch(&name, expected_version, &events))
        }
        Call::Note(n) | Call::Fact(n) => {
            let precondition = n.precondition()?;
            let mut receipt = store.note_if(
                &Note {
                    text: n.text,
                    kind: n.kind,
                    key: n.key,
                    source: n.source,
                    tags: n.tags.unwrap_or_default(),
                    pin: n.pin,
                    event_time: n.event_time,
                    idempotency_key: n.idempotency_key,
                },
                precondition,
            )?;
            receipt["event"].as_object_mut().unwrap().remove("text");
            plain(Ok(receipt))
        }
        Call::Lookup {
            keys,
            max_reads,
            revision,
        } => plain(store.lookup(&keys, max_reads, revision)),
        Call::Verify {
            claims,
            max_reads,
            revision,
        } => {
            let claims = claims
                .into_iter()
                .map(claim)
                .collect::<StoreResult<Vec<_>>>()?;
            let value = store.verify(&claims, max_reads, revision)?;
            let passive = passive::follow_up(store, trace, &evidence_seqs(&value));
            Ok(ToolResult { value, passive })
        }
        Call::Recall {
            query,
            limit,
            budget_chars,
            mode,
            include_superseded,
            demand_decay,
            demand_context,
            thread_id,
        } => {
            let mut value = store.recall_scoped(
                crate::service::recall::Ranking {
                    query: &query,
                    limit,
                    mode: &mode,
                    history: include_superseded,
                },
                budget_chars,
                &demand_decay,
                &demand_context,
                thread_id.as_deref(),
            )?;
            trace.remember(
                store,
                QuerySpec {
                    query,
                    limit,
                    budget_chars,
                    history: include_superseded,
                    demand_decay,
                    demand_context,
                    seqs: project_match_seqs(&value["matches"]),
                },
            );
            compact_evidence(&mut value);
            Ok(ToolResult {
                value,
                passive: Vec::new(),
            })
        }
        Call::TaskStatus {
            thread_id,
            query,
            limit,
            budget_chars,
        } => plain(attached::task_status(
            store.raw_conn(),
            store.namespace(),
            &thread_id,
            &query,
            limit,
            budget_chars,
            &reader,
        )),
        Call::ReadTaskSource {
            thread_id,
            item_id,
            offset,
            budget_chars,
        } => plain(attached::read_task_source(
            store.raw_conn(),
            store.namespace(),
            &thread_id,
            &item_id,
            offset,
            budget_chars,
            &reader,
        )),
        Call::RecordTaskCheck {
            thread_id,
            item_id,
            progress,
            blocker,
            next_check,
        } => {
            let ns = store.namespace().to_string();
            plain(attached::record_task_check(
                store.raw_conn_mut(),
                &ns,
                &thread_id,
                &item_id,
                &progress,
                blocker.as_deref(),
                next_check.as_deref(),
                &reader,
            ))
        }
        Call::LearnRecall {
            query,
            relevant_seq,
            observation_id,
            limit,
            budget_chars,
            include_superseded,
            demand_decay,
            demand_context,
        } => plain(store.learn_recall_with_demand(
            &query,
            relevant_seq,
            &observation_id,
            limit,
            budget_chars,
            include_superseded,
            &demand_decay,
            &demand_context,
        )),
        Call::Wake {
            budget_chars,
            query,
            repository,
            demand_decay,
            demand_context,
            thread_id,
        } => {
            let supplied = query.clone();
            let mut wake = store.wake_scoped(
                budget_chars,
                query.as_deref(),
                repository.as_deref().filter(|s| !s.is_empty()).or(active),
                &demand_decay,
                &demand_context,
                thread_id.as_deref(),
            )?;
            if let Some(query) = supplied.filter(|text| !text.trim().is_empty()) {
                trace.remember(
                    store,
                    QuerySpec {
                        query,
                        limit: WAKE_RANK_LIMIT,
                        budget_chars,
                        history: false,
                        demand_decay,
                        demand_context,
                        seqs: wake.query_seqs,
                    },
                );
            }
            compact_evidence(&mut wake.value);
            // Attached wake already includes the conversation matches in items.
            wake.value.as_object_mut().unwrap().remove("matches");
            Ok(ToolResult {
                value: wake.value,
                passive: Vec::new(),
            })
        }
        Call::Nap { limit } => plain(store.nap(limit)),
        Call::Merge {
            lo,
            hi,
            summary,
            expected_digest,
        } => plain(store.merge(lo, hi, &summary, expected_digest.as_deref())),
        Call::Zoom { lo, hi } => {
            let value = store.zoom(lo, hi)?;
            let passive = passive::follow_up(store, trace, &leaf_seqs(&value));
            Ok(ToolResult { value, passive })
        }
        Call::Consolidate { k, seed, epochs } => plain(store.consolidate(k, seed, epochs)),
        Call::Stats {} => plain(store.committed_stats()),
        Call::Changes {
            since_seq,
            kinds,
            keys,
            limit,
            pointers_only,
        } => plain(store.changes(
            &ChangeQuery {
                since_seq,
                kinds: kinds.unwrap_or_default(),
                keys: keys.unwrap_or_default(),
                limit,
            },
            pointers_only,
        )),
        Call::LeaseAcquire {
            scope,
            holder,
            ttl_secs,
            metadata,
        } => plain(store.lease_acquire(&scope, &holder, ttl_secs, metadata.as_ref())),
        Call::LeaseRenew {
            scope,
            holder,
            epoch,
            ttl_secs,
        } => plain(store.lease_renew(&scope, &holder, epoch, ttl_secs)),
        Call::LeaseRelease {
            scope,
            holder,
            epoch,
        } => plain(store.lease_release(&scope, &holder, epoch)),
        Call::LeaseStatus {
            scope,
            holder,
            include_expired,
        } => plain(store.lease_status(scope.as_deref(), holder.as_deref(), include_expired)),
        Call::LeaseDrop {
            holder,
            handoff,
            actor,
            session,
            source,
            idempotency_key,
        } => {
            let handoff = handoff.map(|text| Handoff {
                text,
                actor,
                session,
                source,
                idempotency_key,
            });
            let mut dropped = store.drop_leases(&holder, handoff.as_ref())?;
            // Like note receipts, the handoff receipt omits the text the caller sent.
            if let Some(event) = dropped["handoff"]["event"].as_object_mut() {
                event.remove("text");
            }
            plain(Ok(dropped))
        }
    }
}
