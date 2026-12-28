//! Command-line adapter for the frozen TaskMem 0.3 interface.
mod args;
mod artifacts;
mod input;
mod json;
mod syntax;

use crate::{
    domain::{ErrorClass, EventKind, StoreError, StoreResult},
    harness::{
        attached::{self, ReaderConfig},
        profile,
    },
    math::theory,
    service::{Note, OpenMode, Store, StoreConfig, coordination::Handoff},
    storage::{coordination::ChangeQuery, events::FactPrecondition},
};
use args::{
    AdminCommand, ArchiveAction, Cli, Command, CoordinationCommand, DemandOptions, FactGuard,
    LeaseAction, ModelCommand, NamespaceAction, RankingOptions, ReadCommand, SkillAction,
    SummaryCommand, WriteCommand, WriteOptions,
};
use serde_json::{Value, json};
use std::{
    ffi::OsString,
    io::{self, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

impl WriteOptions {
    fn admit(
        self,
        store: &mut Store,
        text: String,
        kind: EventKind,
        key: Option<String>,
        precondition: Option<FactPrecondition>,
    ) -> StoreResult<Value> {
        store
            .note_if(
                &Note {
                    text,
                    kind,
                    key,
                    source: self.source,
                    tags: self.tags,
                    pin: self.pin,
                    event_time: self.event_time,
                    idempotency_key: self.idempotency_key,
                },
                precondition,
            )
            .map_err(|e| match e.message.as_str() {
                "only facts require a key" if kind != EventKind::Fact => {
                    StoreError::invalid("A key is supported only for kind='fact'")
                }
                "only facts require a key"
                | "Each key must be nonempty text up to 500 characters, without NUL" => {
                    StoreError::invalid(
                        "fact key must be nonempty text up to 500 characters, without NUL",
                    )
                }
                _ => e,
            })
    }
}

impl FactGuard {
    fn precondition(self) -> StoreResult<Option<FactPrecondition>> {
        if self.if_absent {
            return Ok(Some(FactPrecondition::Absent));
        }
        let unsigned = |n: input::CliInteger, name: &str| {
            u64::try_from(n.source(name)?).map_err(|_| StoreError::invalid(name.to_owned()))
        };
        self.expected_seq
            .map(|seq| {
                Ok(FactPrecondition::Current {
                    seq: unsigned(seq, "expected-seq")?,
                    revision: self
                        .expected_revision
                        .map(|r| unsigned(r, "expected-revision"))
                        .transpose()?,
                })
            })
            .transpose()
    }
}

fn lease(store: &mut Store, action: LeaseAction) -> StoreResult<Value> {
    match action {
        LeaseAction::Acquire {
            scope,
            holder,
            ttl_secs,
            metadata,
        } => {
            let metadata = metadata
                .map(|m| {
                    serde_json::from_str::<Value>(&m)
                        .map_err(|_| StoreError::invalid("metadata must be a JSON object"))
                })
                .transpose()?;
            store.lease_acquire(&scope, &holder, ttl_secs, metadata.as_ref())
        }
        LeaseAction::Renew {
            scope,
            holder,
            epoch,
            ttl_secs,
        } => store.lease_renew(&scope, &holder, epoch, ttl_secs),
        LeaseAction::Release {
            scope,
            holder,
            epoch,
        } => store.lease_release(&scope, &holder, epoch),
        LeaseAction::Status {
            scope,
            holder,
            include_expired,
        } => store.lease_status(scope.as_deref(), holder.as_deref(), include_expired),
        LeaseAction::Drop {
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
            store.drop_leases(&holder, handoff.as_ref())
        }
    }
}

fn recall(
    store: &Store,
    query: &str,
    mode: &str,
    ranking: RankingOptions,
    demand: DemandOptions,
    thread: Option<&str>,
) -> StoreResult<Value> {
    let mut result = store.recall_scoped(
        crate::service::recall::Ranking {
            query,
            limit: ranking.limit,
            mode,
            history: ranking.include_superseded,
        },
        ranking.budget_chars,
        &demand.demand_decay,
        &demand.demand_context,
        thread,
    )?;
    if let Some(info) = result["retrieval"].as_object_mut() {
        match info["method"].as_str() {
            Some("bm25") => {
                info.remove("feature_space");
            }
            Some("metric") if info["index_status"] != "fresh" => {
                info.remove("distance_evaluations");
                info.remove("searched_groups");
            }
            Some("metric") => {
                info.insert("metric_certificate".into(),json!({
                    "scope":"Euclidean feature metric only; no semantic or answer guarantee",
                    "method":"covering-radius triangle inequality over TMIDX001; strict cutoff and source-id ties",
                    "arithmetic":"binary64 with outward-rounded radius and dimension-scaled safety margin",
                    "margin_factor":32.0,"format":"TMIDX001",
                }));
            }
            _ => {}
        }
    }
    Ok(result)
}

fn run(command: Command, config: StoreConfig) -> StoreResult<Value> {
    let no_create = config.mode == OpenMode::ReadWriteExisting;
    // Payload errors for writes, recall and verify precede even opening the store.
    let open = || {
        let mut config = config.clone();
        config.path = input::expand_home(&config.path)?;
        if config.path != std::path::Path::new(":memory:") {
            config.path = std::path::absolute(config.path)?;
        }
        let path = config.path.clone();
        Store::open(config).map_err(|e| match e.class {
            ErrorClass::NotFound if no_create => StoreError::not_found(format!(
                "No TaskMem database at {}; initialize it first",
                path.display()
            )),
            ErrorClass::Database if e.message.starts_with("unable to open database file:") => {
                StoreError::database(e.cli_type, "unable to open database file")
            }
            ErrorClass::Io if matches!(e.cli_type, "FileExistsError" | "NotADirectoryError") => {
                let parent = path.parent().unwrap_or(&path);
                input::path_diagnostic(e, parent)
            }
            _ => e,
        })
    };
    match command {
        Command::Summary(SummaryCommand::Backup { directory })
            if config.path == std::path::Path::new(":memory:") =>
        {
            crate::service::backup::backup_memory(&mut open()?, &directory)
        }
        Command::Summary(SummaryCommand::Backup { directory }) => {
            crate::service::backup::backup(&input::expand_home(&config.path)?, &directory)
        }
        Command::Summary(SummaryCommand::Restore {
            backup_directory,
            directory,
            manifest_sha256,
        }) => crate::service::backup::restore(&backup_directory, &directory, &manifest_sha256),
        Command::Model(ModelCommand::Theory {
            family,
            operation,
            arguments,
            input,
        }) => {
            if family == "catalog" {
                return Ok(theory::catalog());
            }
            let args = input.json(arguments, "arguments")?;
            if operation.is_none() && theory::FAMILIES.contains(&family.as_str()) {
                return Err(StoreError::invalid(
                    "supply an operation name and a JSON object of arguments",
                ));
            }
            theory::run(&family, operation.as_deref().unwrap_or_default(), &args)
        }
        Command::Model(ModelCommand::BuildMetric) => artifacts::build_metric(),
        Command::Admin(AdminCommand::Skills { action }) => {
            let cwd = std::env::current_dir()?;
            match action {
                SkillAction::Install(s) => {
                    crate::skills::install(&s.target, &s.scope, &cwd, s.dry_run)
                }
                SkillAction::Uninstall(s) => {
                    crate::skills::uninstall(&s.target, &s.scope, &cwd, s.dry_run)
                }
            }
        }
        Command::Admin(AdminCommand::Init) => {
            if no_create {
                return Err(StoreError::invalid(
                    "init creates the database; do not combine it with --no-create",
                ));
            }
            let store = open()?;
            Ok(
                json!({"initialized":true,"db":store.path(),"namespace":store.namespace(),"stats":store.stats()?}),
            )
        }
        Command::Write(WriteCommand::Note {
            text,
            input,
            write,
            kind,
            key,
        }) => {
            let text = input.text(text, "text")?;
            let mut store = open()?;
            let kind = EventKind::parse_admissible(&kind).map_err(|_| {
                StoreError::invalid(
                    "kind must be one of decision, error, fact, note, observation, procedure",
                )
            })?;
            write.admit(&mut store, text, kind, key, None)
        }
        Command::Write(WriteCommand::Fact {
            key,
            text,
            input,
            write,
            guard,
        }) => {
            let text = input.text(text, "text")?;
            let precondition = guard.precondition()?;
            write.admit(&mut open()?, text, EventKind::Fact, Some(key), precondition)
        }
        Command::Coordination(CoordinationCommand::Changes {
            since_seq,
            kinds,
            keys,
            limit,
            pointers_only,
        }) => open()?.changes(
            &ChangeQuery {
                since_seq: since_seq.revision()?,
                kinds,
                keys,
                limit,
            },
            pointers_only,
        ),
        Command::Coordination(CoordinationCommand::Lease { action }) => lease(&mut open()?, action),
        Command::Model(ModelCommand::ReadFact { key, budget_chars }) => {
            open()?.read_fact(&key, budget_chars).map_err(|e| {
                if e.message == "Each key must be nonempty text up to 500 characters, without NUL" {
                    StoreError::invalid(
                        "key must be nonempty text up to 500 characters, without NUL",
                    )
                } else {
                    e
                }
            })
        }
        Command::Read(ReadCommand::Lookup { keys, evidence }) => open()?.lookup(
            &keys,
            evidence.max_reads as usize,
            evidence
                .revision
                .map(input::CliInteger::revision)
                .transpose()?,
        ),
        Command::Read(ReadCommand::Verify {
            claims,
            input,
            evidence,
        }) => {
            let value = input.json(claims, "claims")?;
            open()?.verify(
                &input::claims(&value)?,
                evidence.max_reads as usize,
                evidence
                    .revision
                    .map(input::CliInteger::revision)
                    .transpose()?,
            )
        }
        Command::Model(ModelCommand::Profile { repository }) => {
            let store = open()?;
            profile::profile(store.raw_conn(), store.profile_owner(), &repository)
        }
        Command::Model(ModelCommand::Interpret {
            repository,
            text,
            input,
            conversation,
            turn_id,
            direct,
            known,
            change,
            styles,
            checks,
        }) => {
            let text = input.text(text, "text")?;
            let mut store = open()?;
            let owner = store.profile_owner().to_owned();
            let source = if direct {
                profile::Source::Direct
            } else {
                profile::Source::Reported
            };
            let request = profile::TurnRequest {
                repository,
                text,
                source,
                known,
                change,
                styles,
                checks,
                ignore_unrecognized: false,
            };
            profile::interpret_turn(
                store.raw_conn_mut(),
                &owner,
                &conversation,
                &turn_id,
                &request,
            )
        }
        Command::Read(ReadCommand::Wake {
            budget_chars,
            query,
            repository,
            text_only,
            demand,
            thread_id,
        }) => {
            if text_only && repository.as_ref().is_some_and(|s| !s.is_empty()) {
                return Err(StoreError::invalid(
                    "The repository profile is structured. Use JSON output with --repository.",
                ));
            }
            open()?
                .wake_scoped(
                    budget_chars,
                    query.as_deref(),
                    repository.as_deref(),
                    &demand.demand_decay,
                    &demand.demand_context,
                    thread_id.as_deref(),
                )
                .map(|wake| wake.value)
        }
        Command::Read(ReadCommand::Recall {
            query,
            input,
            ranking,
            mode,
            demand,
            thread_id,
            ..
        }) => {
            let query = input.text(query, "query")?;
            let query = if mode == "timeline" {
                &query
            } else {
                query.trim_matches(profile::is_py_space)
            };
            recall(
                &open()?,
                query,
                &mode,
                ranking,
                demand,
                thread_id.as_deref(),
            )
        }
        Command::Read(ReadCommand::LearnRecall {
            query,
            input,
            relevant_seq,
            observation_id,
            ranking,
            demand,
        }) => {
            let query = input.text(query, "query")?;
            open()?
                .learn_recall_with_demand(
                    query.trim_matches(profile::is_py_space),
                    relevant_seq.source("relevant_seq")?,
                    &observation_id,
                    ranking.limit,
                    ranking.budget_chars,
                    ranking.include_superseded,
                    &demand.demand_decay,
                    &demand.demand_context,
                )
                .map_err(|e| {
                    if e.class == ErrorClass::Database && e.message == "Query returned no rows" {
                        StoreError::invalid("Unknown source sequence in this namespace")
                    } else {
                        e
                    }
                })
        }
        Command::Read(ReadCommand::ReadTaskSource {
            thread_id,
            item_id,
            offset,
            budget_chars,
        }) => {
            let store = open()?;
            attached::read_task_source(
                store.raw_conn(),
                store.namespace(),
                &thread_id,
                &item_id,
                offset.bounded("offset", 1 << 53)?,
                budget_chars as i64,
                &ReaderConfig::from_env(),
            )
        }
        Command::Read(ReadCommand::TaskStatus {
            thread_id,
            query,
            limit,
            budget_chars,
        }) => {
            let store = open()?;
            attached::task_status(
                store.raw_conn(),
                store.namespace(),
                &thread_id,
                &query,
                limit as i64,
                budget_chars as i64,
                &ReaderConfig::from_env(),
            )
        }
        Command::Model(ModelCommand::ModelList { after, limit }) => {
            open()?.model_list(limit.try_into().unwrap_or(u32::MAX), &after)
        }
        Command::Model(ModelCommand::ModelCreate {
            name,
            family,
            specification,
            input,
        }) => open()?.model_create(&name, &family, &input.json(specification, "specification")?),
        Command::Model(ModelCommand::ModelAdvance {
            name,
            expected_version,
            event,
            input,
        }) => {
            let mut store = open()?;
            let event = input.json(event, "event")?;
            store.model_advance(
                &name,
                expected_version.bounded("expected_version", i64::MAX - 1)? as u64,
                &event,
            )
        }
        Command::Model(ModelCommand::ModelAdvanceBatch {
            name,
            expected_version,
            events,
            input,
        }) => {
            let mut store = open()?;
            let value = input.json(events, "events")?;
            let events = value.as_array().ok_or_else(|| {
                StoreError::invalid("events must be a list of 1 to 100000 events")
            })?;
            if !(1..=theory::MAX_EVENTS).contains(&events.len()) {
                return Err(StoreError::invalid(
                    "events must be a list of 1 to 100000 events",
                ));
            }
            let version =
                expected_version.bounded("expected_version", i64::MAX - events.len() as i64)?;
            store.model_advance_batch(&name, version as u64, events)
        }
        Command::Model(ModelCommand::ModelRead { name, query }) => open()?.model_read(
            &name,
            query.map(input::CliInteger::json).transpose()?.as_ref(),
        ),
        Command::Summary(SummaryCommand::Nap { limit }) => open()?.nap(limit),
        Command::Summary(SummaryCommand::Merge {
            lo,
            hi,
            summary,
            input,
            summary_option,
            expected_digest,
        }) => {
            let text = input.read(summary, "summary", summary_option)?;
            open()?.merge(
                lo.source("lo")?,
                hi.source("hi")?,
                &text,
                expected_digest.as_deref(),
            )
        }
        Command::Summary(SummaryCommand::Zoom { lo, hi }) => {
            open()?.zoom(lo.source("lo")?, hi.map(|n| n.source("hi")).transpose()?)
        }
        Command::Admin(AdminCommand::ForgetSummary { lo, hi }) => {
            open()?.forget_summary(lo.source("lo")?, hi.source("hi")?)
        }
        Command::Summary(SummaryCommand::Consolidate { k, seed, epochs }) => open()?
            .consolidate(k, seed.source("seed")?, epochs)
            .map_err(|e| {
                if e.message != "invalid consolidation parameters" {
                    return e;
                }
                StoreError::invalid(if !(1..=256).contains(&k) {
                    "k must be an integer between 1 and 256"
                } else if !(1..=100).contains(&epochs) {
                    "epochs must be an integer between 1 and 100"
                } else {
                    "seed must be an integer between 0 and 9223372036854775807"
                })
            }),
        Command::Admin(AdminCommand::Revise { seq, text, input }) => {
            let text = input.text(text, "text")?;
            open()?.revise(seq.source("seq")?, &text)
        }
        Command::Admin(AdminCommand::Redact { seq }) => open()?.redact(seq.source("seq")?),
        Command::Admin(AdminCommand::Namespace {
            action: NamespaceAction::Purge { namespace },
        }) => {
            let store = open()?;
            store.purge_namespace(namespace.as_deref().unwrap_or(store.namespace()))
        }
        Command::Admin(AdminCommand::Archive {
            action: ArchiveAction::Export { file },
        }) => open()?.export_archive(&file),
        Command::Admin(AdminCommand::Archive {
            action: ArchiveAction::Import { file },
        }) => open()?.import_archive(&file),
        Command::Admin(AdminCommand::Gc) => {
            let store = open()?;
            store.gc_sidecars(store.namespace())
        }
        Command::Admin(AdminCommand::Scrub) => open()?.scrub(),
        Command::Summary(SummaryCommand::Stats) => open()?.stats(),
        Command::Summary(SummaryCommand::Usage) => open()?.usage(),
        Command::Summary(SummaryCommand::Export) => Ok(Value::Array(open()?.export()?)),
        Command::Admin(AdminCommand::CodexBlock | AdminCommand::Mcp { .. }) => {
            unreachable!("dispatched before JSON commands")
        }
    }
}

// Keep the service error categories. Translate the short library diagnostics to
// the public v0.3 wording after the operation has selected its own failure.
fn wire_error(err: StoreError) -> StoreError {
    let msg = match err.message.as_str() {
        "at most 32 tags" => "tags must be a list of at most 32 strings",
        "limit must be 1 to 128" => "limit must be an integer between 1 and 128",
        "limit must be 1 to 32" => "limit must be an integer between 1 and 32",
        "too many keys" => "keys must be a list of at most 128 strings",
        "invalid equals text" => "equals must be text up to 64000 characters, without NUL",
        "invalid demand_decay" => {
            "demand_decay must be in (0, 1] with a denominator of at most 16 bits"
        }
        _ => return err,
    };
    StoreError {
        message: msg.into(),
        ..err
    }
}

fn stdout(bytes: &[u8]) -> StoreResult<()> {
    let mut out = io::stdout().lock();
    out.write_all(bytes)?;
    out.flush()?;
    Ok(())
}

fn resolve_namespace(
    explicit_ns: Option<String>,
    explicit_workspace: Option<PathBuf>,
    explicit_db: bool,
) -> StoreResult<String> {
    if let Some(ns) = explicit_ns.or_else(|| std::env::var("TASKMEM_NAMESPACE").ok()) {
        return Ok(ns);
    }
    if let Some(ws) = explicit_workspace {
        let root = crate::harness::attached::git_root(&ws).ok_or_else(|| {
            StoreError::invalid(format!(
                "workspace is not inside a Git checkout: {}",
                ws.display()
            ))
        })?;
        return Ok(crate::harness::hooks::namespace(&root));
    }
    let allow_tmp = explicit_db || std::env::var_os("TASKMEM_ALLOW_TMP").is_some_and(|v| v == "1");
    let resolve_git = |dir: &Path| {
        crate::harness::attached::git_root(dir)
            .filter(|root| {
                allow_tmp
                    || !(crate::harness::attached::temporary_workspace(dir)
                        || crate::harness::attached::temporary_workspace(root))
            })
            .map(|root| crate::harness::hooks::namespace(&root))
    };
    if let Some(ws) = std::env::var_os("TASKMEM_WORKSPACE").filter(|v| !v.is_empty())
        && let Some(ns) = resolve_git(Path::new(&ws))
    {
        return Ok(ns);
    }
    if !explicit_db
        && let Ok(cwd) = std::env::current_dir()
        && let Some(ns) = resolve_git(&cwd)
    {
        return Ok(ns);
    }
    Ok("default".into())
}

fn dispatch(args: Cli) -> StoreResult<()> {
    let explicit_db = args.db.is_some() || std::env::var_os("TASKMEM_DB").is_some();
    let path = args
        .db
        .or_else(|| std::env::var_os("TASKMEM_DB").map(Into::into))
        .unwrap_or_else(|| "~/.taskmem/memory.sqlite3".into());
    let ns = resolve_namespace(args.namespace, args.workspace, explicit_db)?;
    let mut config = StoreConfig::new(path, ns);
    config.profile_owner = args
        .profile_owner
        .or_else(|| std::env::var("TASKMEM_PROFILE_OWNER").ok());
    if args.no_create {
        config.mode = OpenMode::ReadWriteExisting;
    }
    if let Command::Admin(AdminCommand::Mcp {
        tools: crate::mcp::ToolSelection { mode, coordination },
        register_promotion,
        max_frame_bytes,
    }) = args.command
    {
        config.register_promotion = register_promotion;
        let runtime = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()?;
        let result = runtime.block_on(crate::mcp::serve(
            config,
            crate::mcp::ServeOptions {
                tools: mode,
                coordination,
                max_frame_bytes,
                ..Default::default()
            },
        ));
        runtime.shutdown_background();
        return result.map_err(|e| StoreError::internal(e.to_string()));
    }
    if matches!(args.command, Command::Admin(AdminCommand::CodexBlock)) {
        return stdout(include_bytes!("../AGENTS.md"));
    }
    let text_only = matches!(
        args.command,
        Command::Read(
            ReadCommand::Wake {
                text_only: true,
                ..
            } | ReadCommand::Recall {
                text_only: true,
                ..
            }
        )
    );
    let result = run(args.command, config).map_err(wire_error)?;
    if text_only {
        stdout(
            result["text"]
                .as_str()
                .ok_or_else(|| StoreError::internal("Missing text result"))?
                .as_bytes(),
        )
    } else {
        let mut bytes = serde_json::to_vec_pretty(&result)?;
        bytes.push(b'\n');
        stdout(&bytes)
    }
}

pub fn main_entry() -> ExitCode {
    main_from(std::env::args_os())
}

pub fn main_from(argv: impl IntoIterator<Item = OsString>) -> ExitCode {
    #[cfg(feature = "failpoints")]
    if let Err(e) = crate::platform::failpoints::arm() {
        eprintln!("taskmem: {e}");
        return ExitCode::FAILURE;
    }
    let cli = match syntax::parse(argv) {
        Ok(cli) => cli,
        Err(status) => return status,
    };
    let mcp = matches!(cli.command, Command::Admin(AdminCommand::Mcp { .. }));
    match dispatch(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) if e.cli_type == "BrokenPipeError" => ExitCode::SUCCESS,
        Err(e) => {
            if mcp {
                eprintln!("taskmem: {e}");
            } else {
                match &e.detail {
                    // A typed conflict carries the current state for a retry.
                    Some(detail) => eprintln!(
                        "{{\"error\": {}, \"type\": {}, \"detail\": {}}}",
                        json!(e.message),
                        json!(e.cli_type),
                        detail
                    ),
                    None => eprintln!(
                        "{{\"error\": {}, \"type\": {}}}",
                        json!(e.message),
                        json!(e.cli_type)
                    ),
                }
            }
            ExitCode::from(e.exit_code() as u8)
        }
    }
}
