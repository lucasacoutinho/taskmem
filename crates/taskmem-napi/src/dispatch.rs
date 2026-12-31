use serde::Deserialize;
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use taskmem::{
    domain::{Claim, EventKind, RegisterPromotionMode, StoreError, StoreResult},
    harness::{
        attached::{self, ReaderConfig},
        hooks,
        profile::{self, Source, TurnRequest},
    },
    math::theory,
    mcp::{DEFAULT_MAX_FRAME_BYTES, ServeOptions, ToolMode},
    service::{
        Note, OpenMode, Store, StoreConfig, backup,
        coordination::Handoff,
        recall::Ranking,
        refresh::{RefreshOutcome, RefreshPolicy},
    },
    storage::{coordination::ChangeQuery, events::FactPrecondition},
};

#[derive(Deserialize)]
pub(crate) struct OpenOptions {
    pub db_path: Option<String>,
    pub namespace: Option<String>,
    pub profile_owner: Option<String>,
    pub mode: Option<String>,
    pub register_promotion: Option<String>,
}

pub(crate) fn parse_open_options(params_json: &str) -> StoreResult<StoreConfig> {
    let opts: OpenOptions = serde_json::from_str(params_json)
        .map_err(|e| StoreError::invalid(format!("invalid open options: {e}")))?;
    let path: PathBuf = opts
        .db_path
        .unwrap_or_else(|| "~/.taskmem/memory.sqlite3".into())
        .into();
    let namespace = opts.namespace.unwrap_or_else(|| "default".into());
    let mut config = StoreConfig::new(path, namespace);
    config.profile_owner = opts.profile_owner;
    if let Some(mode) = opts.mode {
        config.mode = match mode.as_str() {
            "read_write_create" | "readWriteCreate" => OpenMode::ReadWriteCreate,
            "read_write_existing" | "readWriteExisting" => OpenMode::ReadWriteExisting,
            "read_only" | "readOnly" | "read_only_existing" => OpenMode::ReadOnlyExisting,
            "in_memory" | "inMemory" => OpenMode::InMemory,
            other => return Err(StoreError::invalid(format!("invalid open mode: {other}"))),
        };
    }
    if let Some(promo) = opts.register_promotion {
        config.register_promotion = match promo.as_str() {
            "auto" => RegisterPromotionMode::Auto,
            "off" => RegisterPromotionMode::Off,
            other => {
                return Err(StoreError::invalid(format!(
                    "invalid register_promotion mode: {other}"
                )));
            }
        };
    }
    Ok(config)
}

#[derive(Deserialize)]
pub(crate) struct McpServeParams {
    pub db_path: Option<String>,
    pub namespace: Option<String>,
    pub workspace: Option<String>,
    pub profile_owner: Option<String>,
    pub no_create: Option<bool>,
    pub register_promotion: Option<String>,
    pub tools: Option<String>,
    pub coordination: Option<bool>,
    pub max_frame_bytes: Option<u64>,
    pub repository: Option<String>,
    pub profile_only: Option<bool>,
}

pub(crate) fn parse_mcp_serve_params(
    params_json: &str,
) -> StoreResult<(StoreConfig, ServeOptions)> {
    let opts: McpServeParams = serde_json::from_str(params_json)
        .map_err(|e| StoreError::invalid(format!("invalid mcp options: {e}")))?;
    let path: PathBuf = opts
        .db_path
        .unwrap_or_else(|| "~/.taskmem/memory.sqlite3".into())
        .into();
    let ns = if let Some(ns) = opts.namespace {
        ns
    } else if let Some(ws) = &opts.workspace {
        let root = attached::git_root(Path::new(ws)).ok_or_else(|| {
            StoreError::invalid(format!("workspace is not inside a Git checkout: {ws}"))
        })?;
        hooks::namespace(&root)
    } else if opts.profile_only.unwrap_or(false) {
        "unbound".into()
    } else {
        "default".into()
    };
    let mut config = StoreConfig::new(path, ns);
    config.profile_owner = opts.profile_owner;
    if opts.no_create.unwrap_or(false) {
        config.mode = OpenMode::ReadWriteExisting;
    }
    if let Some(promo) = opts.register_promotion {
        config.register_promotion = match promo.as_str() {
            "auto" => RegisterPromotionMode::Auto,
            "off" => RegisterPromotionMode::Off,
            other => {
                return Err(StoreError::invalid(format!(
                    "invalid register_promotion mode: {other}"
                )));
            }
        };
    }
    let mut selection = match opts.tools.as_deref() {
        Some(raw) => taskmem::mcp::ToolSelection::parse(raw).map_err(StoreError::invalid)?,
        None => taskmem::mcp::ToolSelection {
            mode: ToolMode::Core,
            coordination: false,
        },
    };
    if let Some(coord) = opts.coordination {
        selection.coordination = coord;
    }
    let serve_opts = ServeOptions {
        tools: selection.mode,
        coordination: selection.coordination,
        max_frame_bytes: opts.max_frame_bytes.unwrap_or(DEFAULT_MAX_FRAME_BYTES),
        repository: opts.repository,
        profile_only: opts.profile_only.unwrap_or(false),
    };
    Ok((config, serve_opts))
}

fn parse_params<T: for<'de> Deserialize<'de>>(params_json: &str) -> StoreResult<T> {
    serde_json::from_str(params_json)
        .map_err(|e| StoreError::invalid(format!("invalid arguments: {e}")))
}

fn precondition(
    if_absent: bool,
    expected_seq: Option<i64>,
    expected_revision: Option<i64>,
) -> StoreResult<Option<FactPrecondition>> {
    let unsigned = |name: &str, value: i64| {
        u64::try_from(value)
            .map_err(|_| StoreError::invalid(format!("{name} must be a non-negative integer")))
    };
    match (if_absent, expected_seq, expected_revision) {
        (false, None, None) => Ok(None),
        (true, None, None) => Ok(Some(FactPrecondition::Absent)),
        (true, _, _) => Err(StoreError::invalid(
            "if_absent cannot be combined with expected_seq or expected_revision",
        )),
        (false, Some(seq), rev) => Ok(Some(FactPrecondition::Current {
            seq: unsigned("expected_seq", seq)?,
            revision: rev.map(|r| unsigned("expected_revision", r)).transpose()?,
        })),
        (false, None, Some(_)) => Err(StoreError::invalid(
            "expected_revision requires expected_seq",
        )),
    }
}

fn reader_config(program: Option<String>, max_bytes: Option<u64>) -> ReaderConfig {
    let mut cfg = ReaderConfig::from_env();
    if let Some(p) = program {
        cfg = cfg.with_program(p);
    }
    if let Some(m) = max_bytes {
        cfg = cfg.with_max_bytes(m);
    }
    cfg
}

fn parse_event_kind(kind: Option<&str>) -> StoreResult<EventKind> {
    match kind.unwrap_or("note") {
        "note" => Ok(EventKind::Note),
        "decision" => Ok(EventKind::Decision),
        "observation" => Ok(EventKind::Observation),
        "error" => Ok(EventKind::Error),
        "procedure" => Ok(EventKind::Procedure),
        "fact" => Ok(EventKind::Fact),
        other => Err(StoreError::invalid(format!(
            "invalid kind '{other}'; valid kinds are note, decision, observation, error, procedure, fact"
        ))),
    }
}

pub(crate) fn dispatch_store(store: &mut Store, op: &str, params_json: &str) -> StoreResult<Value> {
    match op {
        "wake" => {
            #[derive(Deserialize)]
            struct P {
                budget_chars: Option<usize>,
                query: Option<String>,
                repository: Option<String>,
                demand_decay: Option<String>,
                demand_context: Option<String>,
                thread_id: Option<String>,
            }
            let p: P = parse_params(params_json)?;
            let wake = store.wake_scoped(
                p.budget_chars.unwrap_or(6000),
                p.query.as_deref(),
                p.repository.as_deref().filter(|s| !s.is_empty()),
                p.demand_decay.as_deref().unwrap_or("1"),
                p.demand_context.as_deref().unwrap_or("unconditional"),
                p.thread_id.as_deref(),
            )?;
            Ok(wake.value)
        }
        "recall" => {
            #[derive(Deserialize)]
            struct P {
                query: String,
                limit: Option<usize>,
                budget_chars: Option<usize>,
                mode: Option<String>,
                include_superseded: Option<bool>,
                demand_decay: Option<String>,
                demand_context: Option<String>,
                thread_id: Option<String>,
            }
            let p: P = parse_params(params_json)?;
            store.recall_scoped(
                Ranking {
                    query: &p.query,
                    limit: p.limit.unwrap_or(8),
                    mode: p.mode.as_deref().unwrap_or("auto"),
                    history: p.include_superseded.unwrap_or(false),
                },
                p.budget_chars.unwrap_or(6000),
                p.demand_decay.as_deref().unwrap_or("1"),
                p.demand_context.as_deref().unwrap_or("unconditional"),
                p.thread_id.as_deref(),
            )
        }
        "note" => {
            #[derive(Deserialize)]
            struct P {
                text: String,
                kind: Option<String>,
                key: Option<String>,
                source: Option<String>,
                tags: Option<Vec<String>>,
                pin: Option<bool>,
                event_time: Option<serde_json::Number>,
                idempotency_key: Option<String>,
                expected_seq: Option<i64>,
                expected_revision: Option<i64>,
                if_absent: Option<bool>,
            }
            let p: P = parse_params(params_json)?;
            let kind = parse_event_kind(p.kind.as_deref())?;
            let prec = precondition(
                p.if_absent.unwrap_or(false),
                p.expected_seq,
                p.expected_revision,
            )?;
            store.note_if(
                &Note {
                    text: p.text,
                    kind,
                    key: p.key,
                    source: p.source,
                    tags: p.tags.unwrap_or_default(),
                    pin: p.pin.unwrap_or(false),
                    event_time: p.event_time,
                    idempotency_key: p.idempotency_key,
                },
                prec,
            )
        }
        "fact" => {
            #[derive(Deserialize)]
            struct P {
                key: String,
                text: String,
                source: Option<String>,
                tags: Option<Vec<String>>,
                pin: Option<bool>,
                event_time: Option<serde_json::Number>,
                idempotency_key: Option<String>,
                expected_seq: Option<i64>,
                expected_revision: Option<i64>,
                if_absent: Option<bool>,
            }
            let p: P = parse_params(params_json)?;
            let prec = precondition(
                p.if_absent.unwrap_or(false),
                p.expected_seq,
                p.expected_revision,
            )?;
            store.note_if(
                &Note {
                    text: p.text,
                    kind: EventKind::Fact,
                    key: Some(p.key),
                    source: p.source,
                    tags: p.tags.unwrap_or_default(),
                    pin: p.pin.unwrap_or(false),
                    event_time: p.event_time,
                    idempotency_key: p.idempotency_key,
                },
                prec,
            )
        }
        "read_fact" => {
            #[derive(Deserialize)]
            struct P {
                key: String,
                budget_chars: Option<usize>,
            }
            let p: P = parse_params(params_json)?;
            store.read_fact(&p.key, p.budget_chars.unwrap_or(8000))
        }
        "lookup" => {
            #[derive(Deserialize)]
            struct P {
                keys: Vec<String>,
                max_reads: Option<usize>,
                revision: Option<i64>,
            }
            let p: P = parse_params(params_json)?;
            store.lookup(&p.keys, p.max_reads.unwrap_or(64), p.revision)
        }
        "verify" => {
            #[derive(Deserialize)]
            struct P {
                claims: Vec<Value>,
                max_reads: Option<usize>,
                revision: Option<i64>,
            }
            let p: P = parse_params(params_json)?;
            let claims = p
                .claims
                .into_iter()
                .map(|value| {
                    if !value.as_object().is_some_and(|m| {
                        m.len() == 2
                            && m.contains_key("key")
                            && (m.contains_key("equals") || m.contains_key("exists"))
                    }) {
                        return Err(StoreError::invalid(
                            "Each claim must contain exactly key and either equals or exists",
                        ));
                    }
                    serde_json::from_value::<Claim>(value)
                        .map_err(|e| StoreError::invalid(e.to_string()))
                })
                .collect::<StoreResult<Vec<_>>>()?;
            store.verify(&claims, p.max_reads.unwrap_or(64), p.revision)
        }
        "zoom" => {
            #[derive(Deserialize)]
            struct P {
                lo: i64,
                hi: Option<i64>,
            }
            let p: P = parse_params(params_json)?;
            store.zoom(p.lo, p.hi)
        }
        "stats" => store.stats(),
        "usage" => store.usage(),
        "record_read" => {
            #[derive(Deserialize)]
            struct P {
                tool: String,
                returned: u32,
                repository: Option<String>,
            }
            let p: P = parse_params(params_json)?;
            store.record_read(&p.tool, p.returned, p.repository.as_deref())?;
            Ok(json!({ "recorded": true }))
        }
        "export" => Ok(Value::Array(store.export()?)),
        "revise" => {
            #[derive(Deserialize)]
            struct P {
                seq: i64,
                text: String,
            }
            let p: P = parse_params(params_json)?;
            store.revise(p.seq, &p.text)
        }
        "redact" => {
            #[derive(Deserialize)]
            struct P {
                seq: i64,
            }
            let p: P = parse_params(params_json)?;
            store.redact(p.seq)
        }
        "scrub" => store.scrub(),
        "nap" => {
            #[derive(Deserialize)]
            struct P {
                limit: Option<usize>,
            }
            let p: P = parse_params(params_json)?;
            store.nap(p.limit.unwrap_or(1))
        }
        "merge" => {
            #[derive(Deserialize)]
            struct P {
                lo: i64,
                hi: i64,
                summary: String,
                expected_digest: Option<String>,
            }
            let p: P = parse_params(params_json)?;
            store.merge(p.lo, p.hi, &p.summary, p.expected_digest.as_deref())
        }
        "forget_summary" => {
            #[derive(Deserialize)]
            struct P {
                lo: i64,
                hi: i64,
            }
            let p: P = parse_params(params_json)?;
            store.forget_summary(p.lo, p.hi)
        }
        "consolidate" => {
            #[derive(Deserialize)]
            struct P {
                k: Option<usize>,
                seed: Option<i64>,
                epochs: Option<usize>,
            }
            let p: P = parse_params(params_json)?;
            store.consolidate(p.k.unwrap_or(8), p.seed.unwrap_or(0), p.epochs.unwrap_or(3))
        }
        "metric_refresh_due" => {
            #[derive(Deserialize)]
            struct P {
                max_pending_changes: Option<u64>,
                max_dirty_seconds: Option<f64>,
            }
            let p: P = parse_params(params_json)?;
            let def = RefreshPolicy::default();
            let policy = RefreshPolicy {
                max_pending_changes: p.max_pending_changes.unwrap_or(def.max_pending_changes),
                max_dirty_seconds: p.max_dirty_seconds.unwrap_or(def.max_dirty_seconds),
            };
            Ok(json!({ "due": store.metric_refresh_due(&policy)? }))
        }
        "refresh_metric_snapshot" => {
            #[derive(Deserialize)]
            struct P {
                max_pending_changes: Option<u64>,
                max_dirty_seconds: Option<f64>,
            }
            let p: P = parse_params(params_json)?;
            let def = RefreshPolicy::default();
            let policy = RefreshPolicy {
                max_pending_changes: p.max_pending_changes.unwrap_or(def.max_pending_changes),
                max_dirty_seconds: p.max_dirty_seconds.unwrap_or(def.max_dirty_seconds),
            };
            match store.refresh_metric_snapshot(&policy, &|| false)? {
                RefreshOutcome::NotDue => Ok(json!({ "outcome": "not_due" })),
                RefreshOutcome::ReadOnly => Ok(json!({ "outcome": "read_only" })),
                RefreshOutcome::Superseded => Ok(json!({ "outcome": "superseded" })),
                RefreshOutcome::Published { source_revision } => {
                    Ok(json!({ "outcome": "published", "source_revision": source_revision }))
                }
            }
        }
        "gc_sidecars" => {
            #[derive(Deserialize)]
            struct P {
                namespace: Option<String>,
            }
            let p: P = parse_params(params_json)?;
            let ns = p.namespace.unwrap_or_else(|| store.namespace().to_owned());
            store.gc_sidecars(&ns)
        }
        "purge_namespace" => {
            #[derive(Deserialize)]
            struct P {
                namespace: Option<String>,
            }
            let p: P = parse_params(params_json)?;
            let ns = p.namespace.unwrap_or_else(|| store.namespace().to_owned());
            store.purge_namespace(&ns)
        }
        "compact_vectors" => {
            #[derive(Deserialize)]
            struct P {
                vacuum: Option<bool>,
            }
            let p: P = parse_params(params_json)?;
            store.compact_vectors(p.vacuum.unwrap_or(false))
        }
        "learn_recall" => {
            #[derive(Deserialize)]
            struct P {
                query: String,
                relevant_seq: i64,
                observation_id: String,
                limit: Option<usize>,
                budget_chars: Option<usize>,
                include_superseded: Option<bool>,
                demand_decay: Option<String>,
                demand_context: Option<String>,
            }
            let p: P = parse_params(params_json)?;
            store.learn_recall_with_demand(
                &p.query,
                p.relevant_seq,
                &p.observation_id,
                p.limit.unwrap_or(8),
                p.budget_chars.unwrap_or(6000),
                p.include_superseded.unwrap_or(false),
                p.demand_decay.as_deref().unwrap_or("1"),
                p.demand_context.as_deref().unwrap_or("unconditional"),
            )
        }
        "changes" => {
            #[derive(Deserialize)]
            struct P {
                since_seq: Option<i64>,
                kinds: Option<Vec<String>>,
                keys: Option<Vec<String>>,
                limit: Option<usize>,
                pointers_only: Option<bool>,
            }
            let p: P = parse_params(params_json)?;
            store.changes(
                &ChangeQuery {
                    since_seq: p.since_seq.unwrap_or(-1),
                    kinds: p.kinds.unwrap_or_default(),
                    keys: p.keys.unwrap_or_default(),
                    limit: p.limit.unwrap_or(32),
                },
                p.pointers_only.unwrap_or(false),
            )
        }
        "lease_acquire" => {
            #[derive(Deserialize)]
            struct P {
                scope: String,
                holder: String,
                ttl_secs: f64,
                metadata: Option<Value>,
            }
            let p: P = parse_params(params_json)?;
            store.lease_acquire(&p.scope, &p.holder, p.ttl_secs, p.metadata.as_ref())
        }
        "lease_renew" => {
            #[derive(Deserialize)]
            struct P {
                scope: String,
                holder: String,
                epoch: u64,
                ttl_secs: f64,
            }
            let p: P = parse_params(params_json)?;
            store.lease_renew(&p.scope, &p.holder, p.epoch, p.ttl_secs)
        }
        "lease_release" => {
            #[derive(Deserialize)]
            struct P {
                scope: String,
                holder: String,
                epoch: u64,
            }
            let p: P = parse_params(params_json)?;
            store.lease_release(&p.scope, &p.holder, p.epoch)
        }
        "lease_status" => {
            #[derive(Deserialize)]
            struct P {
                scope: Option<String>,
                holder: Option<String>,
                include_expired: Option<bool>,
            }
            let p: P = parse_params(params_json)?;
            store.lease_status(
                p.scope.as_deref(),
                p.holder.as_deref(),
                p.include_expired.unwrap_or(false),
            )
        }
        "lease_drop" => {
            #[derive(Deserialize)]
            struct P {
                holder: String,
                handoff: Option<String>,
                actor: Option<String>,
                session: Option<String>,
                source: Option<String>,
                idempotency_key: Option<String>,
            }
            let p: P = parse_params(params_json)?;
            let handoff = p.handoff.map(|text| Handoff {
                text,
                actor: p.actor,
                session: p.session,
                source: p.source,
                idempotency_key: p.idempotency_key,
            });
            store.drop_leases(&p.holder, handoff.as_ref())
        }
        "model_list" => {
            #[derive(Deserialize)]
            struct P {
                limit: Option<u32>,
                after: Option<String>,
            }
            let p: P = parse_params(params_json)?;
            store.model_list(p.limit.unwrap_or(16), p.after.as_deref().unwrap_or(""))
        }
        "model_create" => {
            #[derive(Deserialize)]
            struct P {
                name: String,
                family: String,
                specification: Value,
            }
            let p: P = parse_params(params_json)?;
            store.model_create(&p.name, &p.family, &p.specification)
        }
        "model_read" => {
            #[derive(Deserialize)]
            struct P {
                name: String,
                query: Option<Value>,
            }
            let p: P = parse_params(params_json)?;
            store.model_read(&p.name, p.query.as_ref())
        }
        "model_advance" => {
            #[derive(Deserialize)]
            struct P {
                name: String,
                expected_version: u64,
                event: Value,
            }
            let p: P = parse_params(params_json)?;
            if !(p.event.is_string() || p.event.is_i64() || p.event.is_u64()) {
                return Err(StoreError::invalid(
                    "event must be an integer or string accepted by the stored model",
                ));
            }
            store.model_advance(&p.name, p.expected_version, &p.event)
        }
        "model_advance_batch" => {
            #[derive(Deserialize)]
            struct P {
                name: String,
                expected_version: u64,
                events: Vec<Value>,
            }
            let p: P = parse_params(params_json)?;
            if !(1..=100_000).contains(&p.events.len())
                || !p
                    .events
                    .iter()
                    .all(|v| v.is_string() || v.is_i64() || v.is_u64())
            {
                return Err(StoreError::invalid(
                    "events must contain 1 to 100000 integer or string events",
                ));
            }
            store.model_advance_batch(&p.name, p.expected_version, &p.events)
        }
        "profile" => {
            #[derive(Deserialize)]
            struct P {
                repository: String,
            }
            let p: P = parse_params(params_json)?;
            profile::profile(store.raw_conn(), store.profile_owner(), &p.repository)
        }
        "interpret" => {
            #[derive(Deserialize)]
            struct P {
                repository: String,
                conversation: String,
                turn_id: String,
                text: String,
                source: Option<String>,
                known: Option<Vec<String>>,
                change: Option<String>,
                styles: Option<Vec<String>>,
                checks: Option<Vec<String>>,
                ignore_unrecognized: Option<bool>,
            }
            let p: P = parse_params(params_json)?;
            let source = match p.source.as_deref().unwrap_or("reported") {
                "direct" => Source::Direct,
                "reported" => Source::Reported,
                other => {
                    return Err(StoreError::invalid(format!(
                        "source must be 'direct' or 'reported', got '{other}'"
                    )));
                }
            };
            let mut req = TurnRequest::new(p.repository, p.text, source);
            req.known = p.known.unwrap_or_default();
            req.change = p.change;
            req.styles = p.styles.unwrap_or_default();
            req.checks = p.checks.unwrap_or_default();
            req.ignore_unrecognized = p.ignore_unrecognized.unwrap_or(false);
            let owner = store.profile_owner().to_owned();
            profile::interpret_turn(
                store.raw_conn_mut(),
                &owner,
                &p.conversation,
                &p.turn_id,
                &req,
            )
        }
        "attach_lcode" => {
            #[derive(Deserialize)]
            struct P {
                workspace: String,
                thread_id: String,
                granularity: Option<String>,
                lcode_program: Option<String>,
                max_bytes: Option<u64>,
            }
            let p: P = parse_params(params_json)?;
            let ns = store.namespace().to_owned();
            let cfg = reader_config(p.lcode_program, p.max_bytes);
            attached::attach_lcode(
                store.raw_conn_mut(),
                &ns,
                Path::new(&p.workspace),
                &p.thread_id,
                p.granularity.as_deref(),
                &cfg,
            )
        }
        "detach_lcode" => {
            #[derive(Deserialize)]
            struct P {
                thread_id: String,
            }
            let p: P = parse_params(params_json)?;
            attached::detach_lcode(store.raw_conn(), store.namespace(), &p.thread_id)
        }
        "attached_threads" => {
            let threads = attached::bindings(store.raw_conn(), store.namespace())?;
            Ok(json!({ "threads": threads }))
        }
        "task_status" => {
            #[derive(Deserialize)]
            struct P {
                thread_id: String,
                query: Option<String>,
                limit: Option<i64>,
                budget_chars: Option<i64>,
                lcode_program: Option<String>,
                max_bytes: Option<u64>,
            }
            let p: P = parse_params(params_json)?;
            let cfg = reader_config(p.lcode_program, p.max_bytes);
            attached::task_status(
                store.raw_conn(),
                store.namespace(),
                &p.thread_id,
                p.query.as_deref().unwrap_or("status"),
                p.limit.unwrap_or(4),
                p.budget_chars.unwrap_or(2000),
                &cfg,
            )
        }
        "read_task_source" => {
            #[derive(Deserialize)]
            struct P {
                thread_id: String,
                item_id: String,
                offset: Option<i64>,
                budget_chars: Option<i64>,
                lcode_program: Option<String>,
                max_bytes: Option<u64>,
            }
            let p: P = parse_params(params_json)?;
            let cfg = reader_config(p.lcode_program, p.max_bytes);
            attached::read_task_source(
                store.raw_conn(),
                store.namespace(),
                &p.thread_id,
                &p.item_id,
                p.offset.unwrap_or(0),
                p.budget_chars.unwrap_or(2000),
                &cfg,
            )
        }
        "record_task_check" => {
            #[derive(Deserialize)]
            struct P {
                thread_id: String,
                item_id: String,
                progress: String,
                blocker: Option<String>,
                next_check: Option<String>,
                lcode_program: Option<String>,
                max_bytes: Option<u64>,
            }
            let p: P = parse_params(params_json)?;
            let ns = store.namespace().to_owned();
            let cfg = reader_config(p.lcode_program, p.max_bytes);
            attached::record_task_check(
                store.raw_conn_mut(),
                &ns,
                &p.thread_id,
                &p.item_id,
                &p.progress,
                p.blocker.as_deref(),
                p.next_check.as_deref(),
                &cfg,
            )
        }
        "backup" => {
            #[derive(Deserialize)]
            struct P {
                dest_dir: String,
            }
            let p: P = parse_params(params_json)?;
            match store.path() {
                Some(db_path) => backup::backup(db_path, Path::new(&p.dest_dir)),
                None => backup::backup_memory(store, Path::new(&p.dest_dir)),
            }
        }
        "export_archive" => {
            #[derive(Deserialize)]
            struct P {
                path: String,
            }
            let p: P = parse_params(params_json)?;
            store.export_archive(Path::new(&p.path))
        }
        "import_archive" => {
            #[derive(Deserialize)]
            struct P {
                path: String,
            }
            let p: P = parse_params(params_json)?;
            store.import_archive(Path::new(&p.path))
        }
        other => Err(StoreError::invalid(format!(
            "unknown store operation: {other}"
        ))),
    }
}

pub(crate) fn dispatch_static(op: &str, params_json: &str) -> StoreResult<Value> {
    match op {
        "theory_catalog" => Ok(theory::catalog()),
        "theory_run" => {
            #[derive(Deserialize)]
            struct P {
                family: String,
                operation: String,
                arguments: Option<Value>,
            }
            let p: P = parse_params(params_json)?;
            let args = p.arguments.unwrap_or_else(|| json!({}));
            theory::run(&p.family, &p.operation, &args)
        }
        "backup" => {
            #[derive(Deserialize)]
            struct P {
                db_path: String,
                dest_dir: String,
            }
            let p: P = parse_params(params_json)?;
            backup::backup(Path::new(&p.db_path), Path::new(&p.dest_dir))
        }
        "restore" => {
            #[derive(Deserialize)]
            struct P {
                backup_dir: String,
                dest_dir: String,
                manifest_sha256: String,
            }
            let p: P = parse_params(params_json)?;
            backup::restore(
                Path::new(&p.backup_dir),
                Path::new(&p.dest_dir),
                &p.manifest_sha256,
            )
        }
        "git_root" => {
            #[derive(Deserialize)]
            struct P {
                path: String,
            }
            let p: P = parse_params(params_json)?;
            let root =
                attached::git_root(Path::new(&p.path)).map(|r| r.to_string_lossy().into_owned());
            Ok(json!({ "root": root }))
        }
        "namespace_for_root" => {
            #[derive(Deserialize)]
            struct P {
                root: String,
            }
            let p: P = parse_params(params_json)?;
            Ok(json!({ "namespace": hooks::namespace(Path::new(&p.root)) }))
        }
        "workspace_namespace" => {
            #[derive(Deserialize)]
            struct P {
                path: String,
                allow_tmp: Option<bool>,
            }
            let p: P = parse_params(params_json)?;
            let dir = Path::new(&p.path);
            let allow_tmp = p.allow_tmp.unwrap_or(false);
            let root = attached::git_root(dir).filter(|r| {
                allow_tmp
                    || !(attached::temporary_workspace(dir) || attached::temporary_workspace(r))
            });
            let namespace = root.as_deref().map(hooks::namespace);
            Ok(json!({
                "root": root.map(|r| r.to_string_lossy().into_owned()),
                "namespace": namespace,
            }))
        }
        other => Err(StoreError::invalid(format!(
            "unknown static operation: {other}"
        ))),
    }
}
