use super::input::{
    CliInteger, budget_chars, event_time, max_reads, positive, revision, seed, sequence,
};
use crate::service::RegisterPromotionMode;
use clap::{Args, Parser, Subcommand};
use std::path::PathBuf;

/// The `mcp --tools` value: a frozen tool mode plus the optional coordination tools.
#[derive(Debug, Clone, Copy)]
pub(super) struct ToolSelection {
    pub mode: crate::mcp::ToolMode,
    pub coordination: bool,
}

fn tool_selection(s: &str) -> Result<ToolSelection, String> {
    use crate::mcp::ToolMode;
    let mut mode = None;
    let mut coordination = false;
    for part in s.split(',').map(str::trim) {
        let next = match part {
            "core" => ToolMode::Core,
            "full" => ToolMode::Full,
            "coordination" if !coordination => {
                coordination = true;
                continue;
            }
            "coordination" => return Err("coordination is listed more than once".into()),
            _ => {
                return Err(format!(
                    "invalid tool set '{part}'; use core, full and/or coordination"
                ));
            }
        };
        if mode.replace(next).is_some() {
            return Err("choose one of core or full".into());
        }
    }
    Ok(ToolSelection {
        mode: mode.unwrap_or_default(),
        coordination,
    })
}

#[derive(Parser)]
#[command(
    name = "taskmem",
    disable_help_subcommand = true,
    disable_version_flag = true,
    infer_long_args = true,
    args_override_self = true,
    version = crate::VERSION
)]
pub(super) struct Cli {
    /// SQLite path (TASKMEM_DB, default ~/.taskmem/memory.sqlite3).
    #[arg(long, value_name = "PATH", allow_negative_numbers = true)]
    pub db: Option<PathBuf>,
    /// Memory scope (TASKMEM_NAMESPACE, default default).
    #[arg(long, allow_negative_numbers = true)]
    pub namespace: Option<String>,
    /// Shared user profile in this database.
    #[arg(long, allow_negative_numbers = true)]
    pub profile_owner: Option<String>,
    /// Fail when the database file is missing.
    #[arg(long)]
    pub no_create: bool,
    #[arg(long="version",action=clap::ArgAction::Version)]
    version: Option<bool>,
    #[command(subcommand)]
    pub command: Command,
}
#[derive(Args)]
pub(super) struct Input {
    /// Read text from a UTF-8 file; '-' means stdin
    #[arg(long = "file", value_name = "PATH", allow_negative_numbers = true)]
    pub file: Option<PathBuf>,
    /// Read text from standard input
    #[arg(long = "stdin", conflicts_with = "file")]
    pub stdin: bool,
}
#[derive(Args)]
pub(super) struct WriteOptions {
    /// Provenance such as a file, URL, or task identifier
    #[arg(long = "source", allow_negative_numbers = true)]
    pub source: Option<String>,
    /// Tag; may be repeated
    #[arg(long = "tag", allow_negative_numbers = true)]
    pub tags: Vec<String>,
    /// Prioritize this event in startup context
    #[arg(long = "pin")]
    pub pin: bool,
    /// Unix seconds or timezone-aware ISO-8601
    #[arg(long="event-time", value_parser=event_time, allow_negative_numbers=true)]
    pub event_time: Option<serde_json::Number>,
    /// Stable event key to deduplicate retried/shared writes
    #[arg(long = "idempotency-key", allow_negative_numbers = true)]
    pub idempotency_key: Option<String>,
}
#[derive(Args)]
pub(super) struct FactGuard {
    /// Write only when the current fact for the key has this source sequence
    #[arg(long="expected-seq", value_parser=sequence, allow_negative_numbers=true, conflicts_with="if_absent")]
    pub expected_seq: Option<CliInteger>,
    /// With --expected-seq, also require this value revision, which a revise advances
    #[arg(long="expected-revision", value_parser=sequence, allow_negative_numbers=true, requires="expected_seq")]
    pub expected_revision: Option<CliInteger>,
    /// Write only when the key has no current fact
    #[arg(long = "if-absent")]
    pub if_absent: bool,
}
#[derive(Args)]
pub(super) struct EvidenceOptions {
    /// Source sequence to inspect; default pins current state; -1 means empty history
    #[arg(long="revision", value_parser=revision, allow_negative_numbers=true)]
    pub revision: Option<CliInteger>,
    /// Maximum distinct authoritative key probes, 0-128 (default: 64); not an I/O or token cap
    #[arg(long="max-reads", value_parser=max_reads, allow_negative_numbers=true, default_value="64")]
    pub max_reads: i64,
}
#[derive(Args)]
pub(super) struct RankingOptions {
    #[arg(long="limit", value_parser=positive, allow_negative_numbers=true, default_value="8")]
    pub limit: usize,
    #[arg(long="budget-chars", value_parser=budget_chars, allow_negative_numbers=true, default_value="6000")]
    pub budget_chars: usize,
    /// Include explicitly labeled fact history
    #[arg(long = "include-superseded")]
    pub include_superseded: bool,
}
#[derive(Args)]
pub(super) struct DemandOptions {
    /// Discount per observed recall label, e.g. 3/4 (default: uniform)
    #[arg(
        long = "demand-decay",
        default_value = "1",
        allow_negative_numbers = true
    )]
    pub demand_decay: String,
    /// Optionally condition on the most recent verified source
    #[arg(long="demand-context", value_parser=["unconditional","previous_source"], default_value="unconditional")]
    pub demand_context: String,
}
#[derive(Subcommand)]
pub(super) enum Command {
    /// Check one exact current fact key in the selected namespace
    ReadFact {
        #[arg(allow_negative_numbers = true)]
        key: String,
        #[arg(long="budget-chars", value_parser=budget_chars, allow_negative_numbers=true, default_value="8000")]
        budget_chars: usize,
    },
    /// Evaluate finite instances of the v0.8 memory theory
    Theory {
        /// Use catalog for operations and examples
        #[arg(allow_negative_numbers = true)]
        family: String,
        #[arg(allow_negative_numbers = true)]
        operation: Option<String>,
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        arguments: Option<String>,
        #[command(flatten)]
        input: Input,
    },
    /// List the named streams in this namespace
    ModelList {
        #[arg(long = "after", default_value = "", allow_negative_numbers = true)]
        after: String,
        #[arg(long="limit", value_parser=positive, allow_negative_numbers=true, default_value="16")]
        limit: usize,
    },
    /// Initialize a register, machine portfolio or finite temporal realization
    ModelCreate {
        #[arg(allow_negative_numbers = true)]
        name: String,
        #[arg(value_parser=["register","machine","temporal"])]
        family: String,
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        specification: Option<String>,
        #[command(flatten)]
        input: Input,
    },
    /// Apply one event to a named model
    ModelAdvance {
        #[arg(allow_negative_numbers = true)]
        name: String,
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        expected_version: CliInteger,
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        event: Option<String>,
        #[command(flatten)]
        input: Input,
    },
    /// Apply a batch of events to a named model
    ModelAdvanceBatch {
        #[arg(allow_negative_numbers = true)]
        name: String,
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        expected_version: CliInteger,
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        events: Option<String>,
        #[command(flatten)]
        input: Input,
    },
    /// Read a temporal statistic, inspect a model, or decode an age or candidate
    ModelRead {
        #[arg(allow_negative_numbers = true)]
        name: String,
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        query: Option<CliInteger>,
    },
    /// Build the optional Rust metric candidate filter in the user cache
    BuildMetric,
    /// Read effective instructions for one repository
    Profile {
        #[arg(allow_negative_numbers = true)]
        repository: String,
    },
    /// Interpret one attributed turn with the scoped profile reducer
    Interpret {
        /// Canonical active repository ID
        #[arg(long = "repository", allow_negative_numbers = true)]
        repository: String,
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        text: Option<String>,
        #[command(flatten)]
        input: Input,
        /// Stable conversation ID for clarification replies
        #[arg(long = "conversation", allow_negative_numbers = true)]
        conversation: String,
        /// Stable ID for this turn and its retries
        #[arg(long = "turn-id", allow_negative_numbers = true)]
        turn_id: String,
        /// Input is an original direct user instruction
        #[arg(long = "direct")]
        direct: bool,
        /// Known repository ID; repeat for additional repositories
        #[arg(long = "known", allow_negative_numbers = true)]
        known: Vec<String>,
        /// Active change ID in this repository
        #[arg(long = "change", allow_negative_numbers = true)]
        change: Option<String>,
        /// Additional style phrase
        #[arg(long = "style", allow_negative_numbers = true)]
        styles: Vec<String>,
        /// Additional review-check phrase
        #[arg(long = "check", allow_negative_numbers = true)]
        checks: Vec<String>,
    },
    /// Append a source event
    Note {
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        text: Option<String>,
        #[command(flatten)]
        input: Input,
        #[command(flatten)]
        write: WriteOptions,
        /// Event kind accepted by the store (default: note)
        #[arg(long = "kind", default_value = "note", allow_negative_numbers = true)]
        kind: String,
        /// Stable key; required when kind is fact
        #[arg(long = "key", allow_negative_numbers = true)]
        key: Option<String>,
    },
    /// Write/revise a keyed fact while retaining prior versions
    Fact {
        /// Stable fact key, e.g. project.database
        #[arg(allow_negative_numbers = true)]
        key: String,
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        text: Option<String>,
        #[command(flatten)]
        input: Input,
        #[command(flatten)]
        write: WriteOptions,
        #[command(flatten)]
        guard: FactGuard,
    },
    /// Read admitted notes and facts after a source sequence, oldest first
    Changes {
        /// Return sources after this sequence; -1 reads from the start
        #[arg(long="since-seq", value_parser=revision, allow_negative_numbers=true, default_value="-1")]
        since_seq: CliInteger,
        /// Kind to include; may be repeated
        #[arg(long = "kind", allow_negative_numbers = true)]
        kinds: Vec<String>,
        /// Fact key to include; may be repeated
        #[arg(long = "key", allow_negative_numbers = true)]
        keys: Vec<String>,
        /// Maximum changes, 1-128
        #[arg(long, value_parser=positive, default_value="32")]
        limit: usize,
        /// Return identifiers without stored text
        #[arg(long = "pointers-only")]
        pointers_only: bool,
    },
    /// Claim, renew, release or list expiring leases; leases are not evidence
    Lease {
        #[command(subcommand)]
        action: LeaseAction,
    },
    /// Read exact keyed values together at one source revision
    Lookup {
        /// Fact keys; an absent recorded key returns null
        #[arg(allow_negative_numbers = true)]
        keys: Vec<String>,
        #[command(flatten)]
        evidence: EvidenceOptions,
    },
    /// Verify a conjunction of exact keyed claims at one revision
    Verify {
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        claims: Option<String>,
        #[command(flatten)]
        input: Input,
        #[command(flatten)]
        evidence: EvidenceOptions,
    },
    /// Retrieve evidence for a query
    Recall {
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        query: Option<String>,
        #[command(flatten)]
        input: Input,
        #[command(flatten)]
        ranking: RankingOptions,
        #[arg(long="mode", value_parser=["auto","hybrid","lexical","metric","bm25","messages","passages","timeline"], default_value="auto")]
        mode: String,
        /// Print only the budgeted context, without JSON metadata
        #[arg(long = "text-only")]
        text_only: bool,
        #[command(flatten)]
        demand: DemandOptions,
        /// Read original evidence from this attached lcode task
        #[arg(long = "thread-id", allow_negative_numbers = true)]
        thread_id: Option<String>,
    },
    /// Expand a completed message from an attached task
    ReadTaskSource {
        #[arg(allow_negative_numbers = true)]
        thread_id: String,
        #[arg(allow_negative_numbers = true)]
        item_id: String,
        #[arg(long="offset", value_parser=sequence, allow_negative_numbers=true, default_value="0")]
        offset: CliInteger,
        #[arg(long="budget-chars", value_parser=positive, allow_negative_numbers=true, default_value="4000")]
        budget_chars: usize,
    },
    /// Read the latest checked report or recent progress
    TaskStatus {
        #[arg(allow_negative_numbers = true)]
        thread_id: String,
        #[arg(
            long = "query",
            default_value = "status",
            allow_negative_numbers = true
        )]
        query: String,
        #[arg(long="limit", value_parser=positive, allow_negative_numbers=true, default_value="4")]
        limit: usize,
        #[arg(long="budget-chars", value_parser=budget_chars, allow_negative_numbers=true, default_value="2000")]
        budget_chars: usize,
    },
    /// Record the source that answered a recall query
    LearnRecall {
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        query: Option<String>,
        #[command(flatten)]
        input: Input,
        #[arg(long="relevant-seq", value_parser=sequence, allow_negative_numbers=true)]
        relevant_seq: CliInteger,
        /// Unique key for this labelled demand and its retries
        #[arg(long = "observation-id", allow_negative_numbers = true)]
        observation_id: String,
        #[command(flatten)]
        ranking: RankingOptions,
        #[command(flatten)]
        demand: DemandOptions,
    },
    /// Get budgeted startup context
    Wake {
        #[arg(long="budget-chars", value_parser=budget_chars, allow_negative_numbers=true, default_value="8000")]
        budget_chars: usize,
        /// Optional query to focus startup context
        #[arg(long = "query", allow_negative_numbers = true)]
        query: Option<String>,
        /// Include the effective scoped profile in the JSON result
        #[arg(long = "repository", allow_negative_numbers = true)]
        repository: Option<String>,
        /// Print only the budgeted context
        #[arg(long = "text-only")]
        text_only: bool,
        #[command(flatten)]
        demand: DemandOptions,
        /// Read original evidence from this attached lcode task
        #[arg(long = "thread-id", allow_negative_numbers = true)]
        thread_id: Option<String>,
    },
    /// Offer pending summary tasks; does not generate or write summaries
    Nap {
        #[arg(long="limit", value_parser=positive, allow_negative_numbers=true, default_value="1")]
        limit: usize,
    },
    /// Store an externally written summary for a ready dyadic interval
    Merge {
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        lo: CliInteger,
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        hi: CliInteger,
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        summary: Option<String>,
        #[command(flatten)]
        input: Input,
        /// Summary text; alternative to the positional summary
        #[arg(
            long = "summary",
            value_name = "SUMMARY_OPTION",
            allow_negative_numbers = true
        )]
        summary_option: Option<String>,
        /// Source digest from nap; prevents stale summary writes
        #[arg(long = "expected-digest", allow_negative_numbers = true)]
        expected_digest: Option<String>,
    },
    /// Read a source event or expand a summarized interval
    Zoom {
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        lo: CliInteger,
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        hi: Option<CliInteger>,
    },
    /// Build the local prototype index from a source snapshot
    Consolidate {
        #[arg(long="k", alias="clusters", value_parser=positive, allow_negative_numbers=true, default_value="8")]
        k: usize,
        #[arg(long = "seed", value_parser=seed, allow_negative_numbers = true, default_value = "0")]
        seed: CliInteger,
        #[arg(long="epochs", value_parser=positive, allow_negative_numbers=true, default_value="3")]
        epochs: usize,
    },
    /// Inspect counts, index status, and limitations
    Stats,
    /// Count sources and MCP reads for every namespace in this database
    Usage,
    /// Export this namespace's original events, including fact history, as JSON
    Export,
    /// Capture an existing database and its authoritative arenas
    Backup { directory: PathBuf },
    /// Verify a captured store and publish it into a new directory
    Restore {
        backup_directory: PathBuf,
        directory: PathBuf,
        #[arg(long)]
        manifest_sha256: String,
    },
    /// Initialize the selected local database and namespace
    Init,
    /// Print the optional AGENTS.md integration text; changes no files
    CodexBlock,
    /// Remove data for a namespace.
    Namespace {
        #[command(subcommand)]
        action: NamespaceAction,
    },
    /// Export or import a checksummed logical archive.
    Archive {
        #[command(subcommand)]
        action: ArchiveAction,
    },
    /// Collect obsolete sidecar files for the selected namespace.
    Gc,
    /// Run the MCP stdio server.
    Mcp {
        /// Tools to advertise and accept: core or full, optionally with coordination
        /// (for example core,coordination). coordination alone implies core.
        #[arg(long, default_value = "core", value_parser = tool_selection)]
        tools: ToolSelection,
        #[arg(long, default_value="auto",value_parser=RegisterPromotionMode::parse)]
        register_promotion: RegisterPromotionMode,
        /// Largest accepted request, in bytes before the newline.
        #[arg(long, default_value_t=crate::mcp::DEFAULT_MAX_FRAME_BYTES,value_parser=clap::value_parser!(u64).range(1..))]
        max_frame_bytes: u64,
    },
    /// Replace one source event's text in place; the previous text is not kept
    Revise {
        /// Source sequence number, e.g. 17 or '#17'
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        seq: CliInteger,
        /// Text; alternatively read a UTF-8 file or stdin
        #[arg(allow_negative_numbers = true)]
        text: Option<String>,
        #[command(flatten)]
        input: Input,
    },
    /// Overwrite one source event with a tombstone and drop derived views
    Redact {
        /// Source sequence number, e.g. 17 or '#17'
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        seq: CliInteger,
    },
    /// Retry the storage rewrite after a revise or redact reported it incomplete
    Scrub,
    /// Invalidate a cached summary and its ancestors; keep source events
    ForgetSummary {
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        lo: CliInteger,
        #[arg(value_parser=sequence, allow_negative_numbers=true)]
        hi: CliInteger,
    },
    /// Install or remove the bundled TaskMem skill.
    Skills {
        #[command(subcommand)]
        action: SkillAction,
    },
}

#[derive(Subcommand)]
pub(super) enum SkillAction {
    Install(SkillOptions),
    Uninstall(SkillOptions),
}
#[derive(Args)]
pub(super) struct SkillOptions {
    #[arg(long, value_parser=["claude","codex","agents"])]
    pub target: String,
    #[arg(long, value_parser=["project","user"])]
    pub scope: String,
    #[arg(long)]
    pub dry_run: bool,
}

#[derive(Subcommand)]
pub(super) enum NamespaceAction {
    /// Purge the named namespace, defaulting to the selected namespace.
    Purge { namespace: Option<String> },
}

#[derive(Subcommand)]
pub(super) enum LeaseAction {
    /// Claim a scope; a busy scope reports its current holder
    Acquire {
        #[arg(allow_negative_numbers = true)]
        scope: String,
        #[arg(allow_negative_numbers = true)]
        holder: String,
        /// Lease lifetime in seconds, up to 86400
        #[arg(long = "ttl", allow_negative_numbers = true)]
        ttl_secs: f64,
        /// JSON object stored with the lease, up to 4096 bytes
        #[arg(long, allow_negative_numbers = true)]
        metadata: Option<String>,
    },
    /// Extend a lease held at the given epoch
    Renew {
        #[arg(allow_negative_numbers = true)]
        scope: String,
        #[arg(allow_negative_numbers = true)]
        holder: String,
        /// Fencing epoch returned by acquire
        #[arg(long, value_parser=clap::value_parser!(u64).range(1..))]
        epoch: u64,
        /// Lease lifetime in seconds from now, up to 86400
        #[arg(long = "ttl", allow_negative_numbers = true)]
        ttl_secs: f64,
    },
    /// Release a lease held at the given epoch
    Release {
        #[arg(allow_negative_numbers = true)]
        scope: String,
        #[arg(allow_negative_numbers = true)]
        holder: String,
        /// Fencing epoch returned by acquire
        #[arg(long, value_parser=clap::value_parser!(u64).range(1..))]
        epoch: u64,
    },
    /// List active leases
    Status {
        #[arg(long, allow_negative_numbers = true)]
        scope: Option<String>,
        #[arg(long, allow_negative_numbers = true)]
        holder: Option<String>,
        /// Include leases whose time ran out
        #[arg(long = "include-expired")]
        include_expired: bool,
    },
    /// Release every lease of a holder and optionally record a handoff note atomically
    Drop {
        #[arg(allow_negative_numbers = true)]
        holder: String,
        /// Handoff note text
        #[arg(long, allow_negative_numbers = true)]
        handoff: Option<String>,
        /// Actor recorded in the handoff tags; defaults to the holder
        #[arg(long, allow_negative_numbers = true)]
        actor: Option<String>,
        /// Session recorded in the handoff tags
        #[arg(long, allow_negative_numbers = true)]
        session: Option<String>,
        /// Provenance of the handoff note
        #[arg(long, allow_negative_numbers = true)]
        source: Option<String>,
        /// Stable key to deduplicate a retried handoff
        #[arg(long = "idempotency-key", allow_negative_numbers = true)]
        idempotency_key: Option<String>,
    },
}

#[derive(Subcommand)]
pub(super) enum ArchiveAction {
    /// Write a new logical archive.
    Export { file: PathBuf },
    /// Restore a logical archive into an empty store.
    Import { file: PathBuf },
}
