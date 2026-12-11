//! Attached lcode conversations: original-message evidence for one repository's task threads.
//!
//! Port of the Python 0.3 `conversation.py` and the lcode reply pass of `harness.py`. The scoped
//! `lcode read` export is streamed into a private temporary file under a byte cap and a deadline,
//! then indexed in a temporary on-disk SQLite database for one request. Nothing from an export is
//! kept after the request except recorded task checks and reply marks.

use crate::{
    domain::{ErrorClass, StoreError, StoreResult},
    features::{digest::sha256_hex, unicode},
    harness::profile::{is_py_space, text_arg},
    storage::events::{self, ReplyTime, TaskCheck},
};
use rusqlite::{Connection, OptionalExtension, TransactionBehavior, params};
use serde_json::{Map, Value, json};
use std::{
    ffi::OsString,
    fs::File,
    io::{self, BufRead, BufReader, Read, Seek, Write},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::mpsc,
    thread,
    time::{Duration, Instant},
};

/// Environment setting for the export byte cap.
pub const MAX_BYTES_ENV: &str = "TASKMEM_ATTACHED_MAX_BYTES";
/// Default export byte cap (128 MiB), counting every raw octet including the header and LFs.
pub const DEFAULT_MAX_BYTES: u64 = 128 * 1024 * 1024;
/// Deadline for one `lcode read` export.
pub const EXPORT_TIMEOUT: Duration = Duration::from_secs(60);
/// Deadline for the `lcode threads --json` listing.
pub const LIST_TIMEOUT: Duration = Duration::from_secs(30);
const GIT_TIMEOUT: Duration = Duration::from_secs(3);
const EXPORT_FORMAT: &str = "lcode-messages-v1";
/// Shortest final reply the reply pass saves, in characters.
pub const HANDOFF_MIN: usize = 200;
/// Minimum spacing between reply passes over one repository.
pub const LCODE_INTERVAL_MS: i64 = 60_000;
/// Threads read per reply pass once the repository has been marked.
pub const LCODE_READS: usize = 8;

const PASSAGE_CHARS: usize = 420;
const WHOLE_SOURCE_CHARS: usize = 650;
const EVIDENCE: &str = "Recorded evidence. Check the cited source before acting.";
pub(crate) const UNAVAILABLE: &str = "Original lcode messages are unavailable for this task.";
pub(crate) const SELECT_THREAD: &str =
    "Select the active task's thread_id to read its original conversation.";
const FUNCTION_WORDS: &[&str] = &[
    "a", "an", "the", "is", "was", "were", "are", "be", "been", "being", "did", "does", "do", "of",
    "for", "at", "in", "into", "from", "by", "on", "to", "it", "that", "which", "with", "as",
    "and", "or", "how", "what", "when", "where", "who", "whom", "whose", "why", "many", "much",
];

// ---------------------------------------------------------------------------------------------
// Reader configuration and bounded subprocesses

/// How the lcode reader is launched.
#[derive(Clone, Debug)]
pub struct ReaderConfig {
    /// The lcode executable, `lcode` on `PATH` by default.
    pub program: OsString,
    max_bytes: Result<u64, String>,
    pub export_timeout: Duration,
    pub list_timeout: Duration,
    pub(crate) allow_tmp: bool,
}

impl Default for ReaderConfig {
    fn default() -> Self {
        Self {
            program: OsString::from("lcode"),
            max_bytes: Ok(DEFAULT_MAX_BYTES),
            export_timeout: EXPORT_TIMEOUT,
            list_timeout: LIST_TIMEOUT,
            allow_tmp: true,
        }
    }
}

impl ReaderConfig {
    /// Read the byte cap from `TASKMEM_ATTACHED_MAX_BYTES`. An invalid value does not fail here:
    /// it fails the first attached operation before the reader starts, without echoing the value.
    pub fn from_env() -> Self {
        Self::from_setting(std::env::var_os(MAX_BYTES_ENV).as_deref())
    }

    /// Configuration for a raw `TASKMEM_ATTACHED_MAX_BYTES` value, or the default when unset.
    pub fn from_setting(raw: Option<&std::ffi::OsStr>) -> Self {
        let max_bytes = match raw.map(|v| v.to_str()) {
            None => Ok(DEFAULT_MAX_BYTES),
            Some(Some(v)) => parse_limit(v),
            Some(None) => Err(limit_message()),
        };
        Self {
            max_bytes,
            ..Self::default()
        }
    }

    pub fn with_program(mut self, program: impl Into<OsString>) -> Self {
        self.program = program.into();
        self
    }

    pub fn with_max_bytes(mut self, max_bytes: u64) -> Self {
        self.max_bytes = if max_bytes == 0 {
            Err(limit_message())
        } else {
            Ok(max_bytes)
        };
        self
    }

    /// The configured cap, or the bad-arguments error for an invalid setting.
    pub fn max_bytes(&self) -> StoreResult<u64> {
        self.max_bytes.clone().map_err(StoreError::invalid)
    }
}

fn limit_message() -> String {
    format!("{MAX_BYTES_ENV} must be a positive decimal byte count")
}

/// Parse a positive decimal byte count of ASCII digits that fits an `i64`.
fn parse_limit(raw: &str) -> Result<u64, String> {
    if raw.is_empty() || !raw.bytes().all(|b| b.is_ascii_digit()) {
        return Err(limit_message());
    }
    match raw.parse::<i64>() {
        Ok(v) if v > 0 => Ok(v.unsigned_abs()),
        _ => Err(limit_message()),
    }
}

#[derive(Debug)]
pub(super) enum RunFault {
    Spawn,
    Overflow,
    Timeout,
    Failed,
    Io,
}

fn kill(child: &mut Child) {
    #[cfg(unix)]
    {
        use rustix::process::{Pid, Signal, kill_process_group};
        if let Some(pid) = i32::try_from(child.id()).ok().and_then(Pid::from_raw) {
            let _ = kill_process_group(pid, Signal::KILL);
        }
    }
    let _ = child.kill();
    let _ = child.wait();
}

/// Run `command` with a deadline, copying at most `cap` stdout bytes into `sink`. The child gets
/// no stdin and no stderr. On unix it leads a new process group, killed whole on any failure.
pub(super) fn run_bounded(
    command: &mut Command,
    timeout: Duration,
    cap: u64,
    sink: &mut dyn Write,
) -> Result<(), RunFault> {
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    let deadline = Instant::now() + timeout;
    let mut child = command.spawn().map_err(|_| RunFault::Spawn)?;
    let Some(mut stdout) = child.stdout.take() else {
        kill(&mut child);
        return Err(RunFault::Io);
    };
    let (tx, rx) = mpsc::sync_channel::<io::Result<Vec<u8>>>(4);
    // The copier ends at EOF or at its first send after the receiver is dropped. A descendant that
    // left the process group can hold the pipe open, so a failed run never waits for the copier.
    let copier = thread::spawn(move || {
        let mut buf = vec![0u8; 64 * 1024];
        loop {
            match stdout.read(&mut buf) {
                Ok(0) => return,
                Ok(n) => {
                    if tx.send(Ok(buf[..n].to_vec())).is_err() {
                        return;
                    }
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                Err(e) => {
                    let _ = tx.send(Err(e));
                    return;
                }
            }
        }
    });
    let mut total: u64 = 0;
    let fault = loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        match rx.recv_timeout(remaining) {
            Ok(Ok(chunk)) => {
                total = total.saturating_add(chunk.len() as u64);
                if total > cap {
                    break Some(RunFault::Overflow);
                }
                if sink.write_all(&chunk).is_err() {
                    break Some(RunFault::Io);
                }
            }
            Ok(Err(_)) => break Some(RunFault::Io),
            Err(mpsc::RecvTimeoutError::Timeout) => break Some(RunFault::Timeout),
            Err(mpsc::RecvTimeoutError::Disconnected) => break None,
        }
    };
    if let Some(fault) = fault {
        drop(rx);
        kill(&mut child);
        drop(copier);
        return Err(fault);
    }
    let _ = copier.join();
    loop {
        match child.try_wait() {
            Ok(Some(status)) if status.success() => return Ok(()),
            Ok(Some(_)) => return Err(RunFault::Failed),
            Ok(None) if Instant::now() >= deadline => {
                kill(&mut child);
                return Err(RunFault::Timeout);
            }
            Ok(None) => thread::sleep(Duration::from_millis(5)),
            Err(_) => {
                kill(&mut child);
                return Err(RunFault::Io);
            }
        }
    }
}

/// Test path components and their physical locations (e.g. macOS /tmp -> /private/tmp).
pub(crate) fn temporary_workspace(path: &Path) -> bool {
    let resolved = path.canonicalize().ok();
    let paths = [Some(path), resolved.as_deref()];
    if paths
        .iter()
        .flatten()
        .any(|p| p.components().any(|c| c.as_os_str() == "lcode-evals"))
    {
        return true;
    }
    [
        std::env::temp_dir(),
        PathBuf::from("/tmp"),
        PathBuf::from("/var/tmp"),
    ]
    .iter()
    .any(|dir| {
        let physical = dir.canonicalize().ok();
        paths
            .iter()
            .flatten()
            .any(|p| p.starts_with(dir) || physical.as_ref().is_some_and(|d| p.starts_with(d)))
    })
}

/// The repository identity of a checkout: the common Git directory's parent, so a linked
/// worktree and its primary checkout share one root. Returns `None` outside a checkout.
pub fn git_root(cwd: &Path) -> Option<PathBuf> {
    if !cwd.is_absolute() {
        return None;
    }
    let mut command = Command::new("git");
    command
        .arg("-C")
        .arg(cwd)
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"]);
    for (key, _) in std::env::vars_os() {
        if key.to_string_lossy().starts_with("GIT_") {
            command.env_remove(key);
        }
    }
    let mut out = Vec::new();
    run_bounded(&mut command, GIT_TIMEOUT, 64 * 1024, &mut out).ok()?;
    let text = String::from_utf8(out).ok()?;
    let common = PathBuf::from(text.trim_end_matches(['\r', '\n']));
    let common = common.canonicalize().unwrap_or(common);
    if common.file_name().is_some_and(|n| n == ".git") {
        common.parent().map(Path::to_path_buf)
    } else {
        Some(common)
    }
}

// ---------------------------------------------------------------------------------------------
// Export

/// A failure to read the archive: the evidence is unavailable, or the request itself failed.
/// The error classes the reference raises as `ValueError` while reading an export.
fn is_bad_input(e: &StoreError) -> bool {
    matches!(
        e.class,
        ErrorClass::Invalid | ErrorClass::Json | ErrorClass::Schema
    )
}

enum Fault {
    Unavailable,
    Store(StoreError),
}

impl From<StoreError> for Fault {
    fn from(e: StoreError) -> Self {
        Self::Store(e)
    }
}

impl From<rusqlite::Error> for Fault {
    fn from(e: rusqlite::Error) -> Self {
        Self::Store(e.into())
    }
}

fn unavailable_error() -> StoreError {
    StoreError::new(
        ErrorClass::Io,
        "ArchiveUnavailable",
        "lcode message history unavailable",
    )
}

fn settle<T>(r: Result<T, Fault>) -> StoreResult<T> {
    r.map_err(|f| match f {
        Fault::Unavailable => unavailable_error(),
        Fault::Store(e) => e,
    })
}

fn malformed() -> StoreError {
    StoreError::invalid("lcode export is not valid JSON lines")
}

/// The validated records of one complete export, read back from its private temporary file.
struct Export {
    lines: io::Lines<BufReader<File>>,
}

impl Iterator for Export {
    type Item = StoreResult<Value>;
    fn next(&mut self) -> Option<Self::Item> {
        let line = self.lines.next()?;
        Some(
            line.map_err(|_| malformed())
                .and_then(|l| serde_json::from_str(&l).map_err(|_| malformed())),
        )
    }
}

fn check_thread(thread: &str) -> StoreResult<()> {
    text_arg(thread, "thread_id", 200)?;
    if thread.starts_with('-') {
        return Err(StoreError::invalid("Invalid thread ID"));
    }
    Ok(())
}

fn exported(
    root: &Path,
    thread: &str,
    head: Option<u64>,
    tail: Option<u64>,
    config: &ReaderConfig,
) -> Result<Export, Fault> {
    check_thread(thread)?;
    let cap = config.max_bytes()?;
    let mut command = Command::new(&config.program);
    command
        .current_dir(root)
        .args(["read", thread, "--messages"]);
    if let Some(n) = head {
        command.arg("--head").arg(n.to_string());
    }
    if let Some(n) = tail {
        command.arg("--tail").arg(n.to_string());
    }
    // A partial export is never a snapshot: on any failure the temporary file is dropped whole.
    let mut file = tempfile::tempfile().map_err(StoreError::from)?;
    run_bounded(&mut command, config.export_timeout, cap, &mut file)
        .map_err(|_| Fault::Unavailable)?;
    file.rewind().map_err(StoreError::from)?;
    let mut lines = BufReader::new(file).lines();
    let header: Value = match lines.next() {
        Some(Ok(line)) => serde_json::from_str(&line).map_err(|_| malformed())?,
        _ => return Err(malformed().into()),
    };
    let workspace = header
        .get("workspace")
        .and_then(Value::as_str)
        .map(Path::new);
    if header.get("format").and_then(Value::as_str) != Some(EXPORT_FORMAT)
        || header.get("thread").and_then(Value::as_str) != Some(thread)
        || workspace.is_some_and(|p| !config.allow_tmp && temporary_workspace(p))
        || workspace.and_then(git_root).as_deref() != Some(root)
    {
        return Err(StoreError::invalid(
            "lcode thread workspace differs from the attached repository",
        )
        .into());
    }
    Ok(Export { lines })
}

fn root_text(root: &Path) -> StoreResult<&str> {
    root.to_str()
        .ok_or_else(|| StoreError::invalid("repository root must be valid UTF-8"))
}

// ---------------------------------------------------------------------------------------------
// Bindings

/// Bind an lcode thread to this repository's namespace after lcode confirms its workspace.
pub fn attach_lcode(
    conn: &mut Connection,
    namespace: &str,
    root: &Path,
    thread: &str,
    granularity: Option<&str>,
    config: &ReaderConfig,
) -> StoreResult<Value> {
    if granularity.is_some_and(|g| g != "messages" && g != "passages") {
        return Err(StoreError::invalid(
            "Source search must use messages or passages",
        ));
    }
    let workspace = root_text(root)?.to_owned();
    drop(settle(exported(root, thread, Some(0), None, config))?);
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    events::attach(
        &tx,
        namespace,
        &events::AttachedThread {
            thread: thread.to_owned(),
            workspace: workspace.clone(),
            granularity: granularity.map(str::to_owned),
        },
    )?;
    let selected =
        binding(&tx, namespace, thread)?.map_or_else(|| "messages".to_owned(), |(_, g)| g);
    tx.commit()?;
    Ok(json!({"thread_id": thread, "repository": workspace, "granularity": selected}))
}

/// Remove a binding. Its task checks and retrieval mode go with it.
pub fn detach_lcode(conn: &Connection, namespace: &str, thread: &str) -> StoreResult<Value> {
    let removed = events::detach(conn, namespace, thread)?;
    Ok(json!({"thread_id": thread, "detached": removed}))
}

/// Threads bound to this namespace, in name order.
pub fn bindings(conn: &Connection, namespace: &str) -> StoreResult<Vec<String>> {
    Ok(events::attached(conn, namespace)?
        .into_iter()
        .map(|t| t.thread)
        .collect())
}

fn binding(
    conn: &Connection,
    namespace: &str,
    thread: &str,
) -> StoreResult<Option<(String, String)>> {
    Ok(events::attached(conn, namespace)?
        .into_iter()
        .find(|t| t.thread == thread)
        .map(|t| {
            (
                t.workspace,
                t.granularity.unwrap_or_else(|| "messages".to_owned()),
            )
        }))
}

// ---------------------------------------------------------------------------------------------
// Text helpers (offsets count Unicode scalar values, as Python string indices do)

/// The SHA-256 of a text's UTF-8 bytes.
pub fn fingerprint(text: &str) -> String {
    sha256_hex(text.as_bytes())
}

fn short_ref(item: &str) -> String {
    format!("@{}", &fingerprint(item)[..20])
}

fn char_len(s: &str) -> usize {
    s.chars().count()
}

fn byte_at(s: &str, index: usize) -> usize {
    s.char_indices().nth(index).map_or(s.len(), |(b, _)| b)
}

fn char_slice(s: &str, start: usize, end: usize) -> &str {
    let a = byte_at(s, start);
    let b = a + byte_at(&s[a..], end.saturating_sub(start));
    &s[a..b]
}

fn py_strip(s: &str) -> &str {
    s.trim_matches(is_py_space)
}

fn integer(value: i64, name: &str, lo: i64, hi: i64) -> StoreResult<()> {
    if (lo..=hi).contains(&value) {
        Ok(())
    } else {
        Err(StoreError::invalid(format!(
            "{name} must be an integer between {lo} and {hi}"
        )))
    }
}

fn truthy(v: Option<&Value>) -> bool {
    match v {
        None | Some(Value::Null) => false,
        Some(Value::Bool(b)) => *b,
        Some(Value::Number(n)) => n.as_f64().is_some_and(|f| f != 0.0),
        Some(Value::String(s)) => !s.is_empty(),
        Some(Value::Array(a)) => !a.is_empty(),
        Some(Value::Object(o)) => !o.is_empty(),
    }
}

/// Whether a query only asks for the task's status.
pub fn status_question(query: &str) -> bool {
    let words = unicode::casefold_words(query);
    let w: Vec<&str> = words.iter().map(String::as_str).collect();
    let so = |s: &str| s.len() >= 2 && s.starts_with('s') && s[1..].bytes().all(|b| b == b'o');
    let done = |s: &str| s == "done" || s == "finished";
    let status = |s: &str| matches!(s, "status" | "statuss" | "update" | "updates");
    match w.as_slice() {
        [a] if so(a) => true,
        [a, "are", "we", d] if so(a) && done(d) => true,
        ["are", "we", d] if done(d) => true,
        [s] if status(s) => true,
        ["any" | "quick" | "current" | "task" | "project", s] if status(s) => true,
        ["how", "s" | "is", "it" | "this", "going"] => true,
        ["how", "s" | "is", "the", "task", "going"] => true,
        ["where", "are", "we"] | ["where", "do", "we", "stand"] => true,
        ["what", "s" | "is", rest @ ..] => matches!(
            rest,
            ["status" | "latest" | "progress"] | ["the" | "our", "status" | "latest" | "progress"]
        ),
        _ => false,
    }
}

fn boundary_end(window: &[char], prev: Option<char>, i: usize) -> Option<usize> {
    let c = window[i];
    let space_run = |from: usize| {
        let mut j = from;
        while j < window.len() && is_py_space(window[j]) {
            j += 1;
        }
        j
    };
    if c == '\n' {
        let run = space_run(i + 1);
        if let Some(k) = (i + 1..run).rev().find(|&k| window[k] == '\n') {
            return Some(k + 1);
        }
    }
    let before = if i == 0 { prev } else { Some(window[i - 1]) };
    if before.is_some_and(|b| matches!(b, '.' | '!' | '?')) && is_py_space(c) {
        return Some(space_run(i));
    }
    (c == '\n').then_some(i + 1)
}

/// Partition a source at sentence, line or word boundaries into `(start, end)` character ranges.
pub fn passage_ranges(text: &str) -> Vec<(usize, usize)> {
    let n = char_len(text);
    let mut ranges = Vec::new();
    let mut start = 0;
    let mut start_byte = 0;
    let mut prev: Option<char> = None;
    while start < n {
        let window: Vec<char> = text[start_byte..].chars().take(PASSAGE_CHARS).collect();
        let mut width = window.len();
        if start + width < n {
            let mut best: Option<usize> = None;
            let mut i = 0;
            while i < window.len() {
                match boundary_end(&window, prev, i) {
                    Some(e) => {
                        if e > PASSAGE_CHARS / 3 {
                            best = Some(best.map_or(e, |b| b.max(e)));
                        }
                        i = e.max(i + 1);
                    }
                    None => i += 1,
                }
            }
            let word_end = window[PASSAGE_CHARS / 2..]
                .iter()
                .rposition(|&c| c == ' ')
                .map_or(0, |p| PASSAGE_CHARS / 2 + p + 1);
            width = best.unwrap_or(if word_end == 0 { width } else { word_end });
        }
        ranges.push((start, start + width));
        prev = window.get(width.wrapping_sub(1)).copied();
        start_byte += window[..width].iter().map(|c| c.len_utf8()).sum::<usize>();
        start += width;
    }
    ranges
}

// ---------------------------------------------------------------------------------------------
// One request's source snapshot

struct Source {
    item: Option<String>,
    reference: Option<String>,
    role: String,
    seq: Option<i64>,
    text: String,
    start: usize,
    end: usize,
    anchor: usize,
}

/// Temporary disk-backed search over one original-message snapshot and the current notes.
struct Conversation {
    db: Connection,
    thread: String,
    granularity: String,
    phrase_search: bool,
}

impl Conversation {
    fn build(
        thread: &str,
        messages: Export,
        notes: Vec<(i64, String, String)>,
        granularity: &str,
    ) -> StoreResult<Self> {
        if !matches!(granularity, "messages" | "passages" | "timeline") {
            return Err(StoreError::invalid("Unknown source search mode"));
        }
        // An empty path is a private temporary database that SQLite spills to disk.
        let db = Connection::open("")?;
        db.execute_batch(
            "CREATE TABLE source (pos INTEGER PRIMARY KEY, item TEXT UNIQUE, ref TEXT,
                role TEXT, seq INTEGER, active INTEGER, text TEXT NOT NULL);
             CREATE INDEX source_ref ON source(ref);
             CREATE VIRTUAL TABLE passage USING fts5(text, source_pos UNINDEXED, start UNINDEXED, end UNINDEXED);
             BEGIN;",
        )?;
        {
            let mut insert = db
                .prepare("INSERT INTO source(item,ref,role,seq,active,text) VALUES(?,?,?,?,?,?)")?;
            for m in messages {
                let m = m?;
                let kind = m
                    .get("kind")
                    .and_then(Value::as_str)
                    .ok_or_else(malformed)?;
                if kind != "user_message" && kind != "assistant_message" {
                    continue;
                }
                let text = m
                    .get("text")
                    .and_then(Value::as_str)
                    .ok_or_else(malformed)?;
                if py_strip(text).is_empty() {
                    continue;
                }
                let item = m.get("id").and_then(Value::as_str).ok_or_else(malformed)?;
                insert
                    .execute(params![
                        item,
                        short_ref(item),
                        kind,
                        Option::<i64>::None,
                        truthy(m.get("active")),
                        text
                    ])
                    .map_err(|_| StoreError::invalid("lcode export repeats a message ID"))?;
            }
            for (seq, kind, text) in notes {
                insert.execute(params![
                    Option::<String>::None,
                    Option::<String>::None,
                    kind,
                    seq,
                    false,
                    text
                ])?;
            }
        }
        db.execute_batch("COMMIT")?;
        Ok(Self {
            db,
            thread: thread.to_owned(),
            granularity: granularity.to_owned(),
            phrase_search: true,
        })
    }

    fn exact(&self, item: &str) -> StoreResult<(String, String, String, String)> {
        let mut stmt = self
            .db
            .prepare("SELECT item,ref,text,role FROM source WHERE item=?1 OR ref=?1 LIMIT 2")?;
        let rows = stmt
            .query_map([item], |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?, r.get(3)?)))?
            .collect::<rusqlite::Result<Vec<_>>>()?;
        match <[_; 1]>::try_from(rows) {
            Ok([row]) => Ok(row),
            Err(_) => Err(StoreError::invalid(
                "Source is absent or ambiguous in this thread snapshot",
            )),
        }
    }

    fn before_prompt(&self, query: &str) -> StoreResult<Option<i64>> {
        let last: Option<(i64, String, bool)> = self
            .db
            .query_row(
                "SELECT pos,text,active FROM source WHERE item IS NOT NULL AND role='user_message'
                 ORDER BY pos DESC LIMIT 1",
                [],
                |r| Ok((r.get(0)?, r.get(1)?, r.get(2)?)),
            )
            .optional()?;
        let fold = |s: &str| unicode::casefold(py_strip(s));
        Ok(last
            .and_then(|(pos, text, active)| (active && fold(&text) == fold(query)).then_some(pos)))
    }

    fn latest_check(
        &self,
        store: &Connection,
        namespace: &str,
        before: Option<i64>,
    ) -> StoreResult<Option<TaskCheck>> {
        let mut candidates = Vec::new();
        for mark in events::checks(store, namespace, &self.thread)? {
            let row: Option<(i64, String)> = self
                .db
                .query_row(
                    "SELECT pos,text FROM source WHERE item=?",
                    [&mark.item],
                    |r| Ok((r.get(0)?, r.get(1)?)),
                )
                .optional()?;
            if let Some((pos, text)) = row
                && before.is_none_or(|b| pos < b)
            {
                candidates.push((
                    Candidate {
                        position: pos.unsigned_abs(),
                        recorded: mark.digest.clone(),
                        visible: fingerprint(&text),
                    },
                    mark,
                ));
            }
        }
        let list: Vec<Candidate> = candidates.iter().map(|(c, _)| c.clone()).collect();
        Ok(latest_check(&list).and_then(|p| {
            candidates
                .into_iter()
                .find(|(c, _)| c.position == p)
                .map(|(_, m)| m)
        }))
    }

    fn first_passages(
        &self,
        expr: &str,
        limit: usize,
        before: Option<i64>,
    ) -> StoreResult<Vec<(i64, usize, usize)>> {
        let mut stmt = self.db.prepare(
            "SELECT source_pos,start,end FROM passage JOIN source ON pos=source_pos
             WHERE passage MATCH ?1 AND (item IS NULL OR ?2 IS NULL OR pos < ?2)
             ORDER BY rank,passage.rowid",
        )?;
        let mut rows = stmt.query(params![expr, before])?;
        let mut selected: Vec<(i64, usize, usize)> = Vec::new();
        while let Some(r) = rows.next()? {
            let pos: i64 = r.get(0)?;
            if selected.iter().any(|s| s.0 == pos) {
                continue;
            }
            let start: i64 = r.get(1)?;
            let end: i64 = r.get(2)?;
            selected.push((
                pos,
                start.unsigned_abs() as usize,
                end.unsigned_abs() as usize,
            ));
            if selected.len() == limit {
                break;
            }
        }
        Ok(selected)
    }

    fn index(&self) -> StoreResult<()> {
        self.db.execute_batch("BEGIN")?;
        {
            let mut read = self
                .db
                .prepare("SELECT pos,text FROM source ORDER BY pos")?;
            let mut insert = self.db.prepare("INSERT INTO passage VALUES(?,?,?,?)")?;
            let mut rows = read.query([])?;
            while let Some(r) = rows.next()? {
                let pos: i64 = r.get(0)?;
                let text: String = r.get(1)?;
                let ranges = if self.granularity == "passages" {
                    passage_ranges(&text)
                } else {
                    vec![(0, char_len(&text))]
                };
                for (a, b) in ranges {
                    insert.execute(params![char_slice(&text, a, b), pos, a as i64, b as i64])?;
                }
            }
        }
        self.db.execute_batch("COMMIT")?;
        Ok(())
    }

    fn source_at(&self, pos: i64) -> StoreResult<Source> {
        Ok(self.db.query_row(
            "SELECT item,ref,role,seq,text FROM source WHERE pos=?",
            [pos],
            |r| {
                Ok(Source {
                    item: r.get(0)?,
                    reference: r.get(1)?,
                    role: r.get(2)?,
                    seq: r.get(3)?,
                    text: r.get(4)?,
                    start: 0,
                    end: 0,
                    anchor: 0,
                })
            },
        )?)
    }

    fn ranked(&self, query: &str, limit: usize, before: Option<i64>) -> StoreResult<Vec<Source>> {
        let words = unicode::casefold_words(query);
        let mut tokens: Vec<&str> = Vec::new();
        for w in &words {
            if !tokens.contains(&w.as_str()) {
                tokens.push(w);
            }
        }
        tokens.truncate(32);
        if tokens.is_empty() {
            return Ok(Vec::new());
        }
        self.index()?;
        let expr = tokens
            .iter()
            .map(|t| format!("\"{t}\""))
            .collect::<Vec<_>>()
            .join(" OR ");
        let mut selected = self.first_passages(&expr, limit, before)?;
        if self.phrase_search && self.granularity == "passages" && !selected.is_empty() {
            let mut phrases: Vec<String> = Vec::new();
            for pair in words.iter().take(32).collect::<Vec<_>>().windows(2) {
                let (a, b) = (pair[0].as_str(), pair[1].as_str());
                let phrase = format!("\"{a} {b}\"");
                if !FUNCTION_WORDS.contains(&a)
                    && !FUNCTION_WORDS.contains(&b)
                    && !phrases.contains(&phrase)
                {
                    phrases.push(phrase);
                }
            }
            let long_source = selected.iter().try_fold(false, |found, (pos, _, _)| {
                if found {
                    return Ok::<bool, StoreError>(true);
                }
                Ok(char_len(&self.source_at(*pos)?.text) > WHOLE_SOURCE_CHARS)
            })?;
            if !phrases.is_empty() && long_source {
                let mut all = vec![expr];
                all.extend(phrases);
                let expanded = self.first_passages(&all.join(" OR "), limit, before)?;
                // Phrases nominate sources; keep term-selected offsets for sources both found.
                let same = expanded.len() == selected.len()
                    && expanded.iter().all(|e| selected.iter().any(|s| s.0 == e.0));
                if !same {
                    selected = expanded
                        .into_iter()
                        .map(|e| *selected.iter().find(|s| s.0 == e.0).unwrap_or(&e))
                        .collect();
                }
            }
        }
        selected
            .into_iter()
            .map(|(pos, start, end)| {
                let mut s = self.source_at(pos)?;
                s.start = start;
                s.end = end;
                Ok(s)
            })
            .collect()
    }

    fn rows(
        &self,
        sql: &str,
        args: impl rusqlite::Params,
        anchor_query: Option<&str>,
    ) -> StoreResult<Vec<Source>> {
        let mut stmt = self.db.prepare(sql)?;
        let rows = stmt
            .query_map(args, |r| {
                Ok(Source {
                    item: r.get(0)?,
                    reference: r.get(1)?,
                    role: r.get(2)?,
                    seq: r.get(3)?,
                    text: r.get(4)?,
                    start: 0,
                    end: 0,
                    anchor: 0,
                })
            })?
            .collect::<rusqlite::Result<Vec<_>>>()?;
        Ok(rows
            .into_iter()
            .map(|mut s| {
                if let Some(q) = anchor_query {
                    s.anchor = s.text.find(q).map_or(0, |b| char_len(&s.text[..b]));
                }
                s
            })
            .collect())
    }

    fn search(
        &self,
        query: &str,
        limit: i64,
        budget_chars: i64,
        status: bool,
        check: Option<&TaskCheck>,
        before: Option<i64>,
    ) -> StoreResult<Value> {
        text_arg(query, "query", 16000)?;
        integer(limit, "limit", 1, 128)?;
        integer(budget_chars, "budget_chars", 0, 100_000)?;
        let limit_n = limit.unsigned_abs() as usize;
        let budget = budget_chars.unsigned_abs() as usize;
        let (rows, method) = if let (true, Some(check)) = (status, check) {
            let body = [
                ("progress", Some(&check.progress)),
                ("blocker", check.blocker.as_ref()),
                ("next_check", check.next_check.as_ref()),
            ]
            .iter()
            .filter_map(|(k, v)| v.map(|v| format!("{k}: {v}")))
            .collect::<Vec<_>>()
            .join("\n");
            let row = Source {
                item: Some(check.item.clone()),
                reference: Some(short_ref(&check.item)),
                role: "assistant_message".into(),
                seq: None,
                text: body,
                start: 0,
                end: 0,
                anchor: 0,
            };
            (vec![row], "recorded_check")
        } else if status {
            let rows = self.rows(
                "SELECT item,ref,role,seq,text FROM source
                 WHERE item IS NOT NULL AND (?1 IS NULL OR pos < ?1) ORDER BY pos DESC LIMIT ?2",
                params![before, limit],
                None,
            )?;
            (rows, "recent_messages")
        } else if self.granularity == "timeline" {
            let rows = self.rows(
                "SELECT item,ref,role,seq,text FROM source
                 WHERE item IS NOT NULL AND active=0 AND (?2 IS NULL OR pos < ?2) AND instr(text, ?1) > 0
                 ORDER BY pos LIMIT ?3",
                params![query, before, limit],
                Some(query),
            )?;
            (rows, "chronological_literal")
        } else {
            let method = if self.granularity == "passages" {
                "passage_bm25"
            } else {
                "source_bm25"
            };
            (self.ranked(query, limit_n, before)?, method)
        };
        let mut text = char_slice(EVIDENCE, 0, budget).to_owned();
        let mut used = char_len(&text);
        let excerpt_budget = (budget - used) / limit_n;
        let whole_source_limit = WHOLE_SOURCE_CHARS.max(excerpt_budget);
        let query_len = char_len(query);
        let mut truncated = used < char_len(EVIDENCE);
        let mut matches = Vec::new();
        for row in rows {
            let label = match (&row.item, row.seq) {
                (None, seq) => format!("note #{}", seq.map_or("None".into(), |s| s.to_string())),
                (Some(_), _) => format!(
                    "{} {}",
                    row.role,
                    row.reference.as_deref().unwrap_or_default()
                ),
            };
            let prefix = format!("\n[{label}] ");
            let prefix_len = char_len(&prefix);
            let Some(room) = budget.checked_sub(used + prefix_len).filter(|r| *r > 0) else {
                truncated = true;
                break;
            };
            let total = char_len(&row.text);
            let (mut start, mut end) = (0, total);
            if method == "chronological_literal" {
                if room < query_len {
                    truncated = true;
                    break;
                }
                let width = room.min(query_len.max(excerpt_budget.saturating_sub(prefix_len)));
                let centered = row.anchor.saturating_sub((width - query_len) / 2);
                start = centered.min(end.saturating_sub(width));
                end = start + width;
            } else if !status && end > whole_source_limit.min(room) {
                start = row.start;
                end = row.end;
            }
            let excerpt = char_slice(&row.text, start, end.min(start + room));
            let excerpt_len = char_len(excerpt);
            let partial = excerpt_len < total;
            truncated |= partial;
            text.push_str(&prefix);
            text.push_str(excerpt);
            used += prefix_len + excerpt_len;
            let mut m = Map::new();
            match &row.item {
                None => {
                    m.insert("origin".into(), json!("note"));
                    m.insert("seq".into(), json!(row.seq));
                }
                Some(item) => {
                    m.insert("origin".into(), json!("lcode"));
                    m.insert("thread_id".into(), json!(self.thread));
                    m.insert("item_id".into(), json!(item));
                    m.insert("ref".into(), json!(row.reference));
                    m.insert("role".into(), json!(row.role));
                }
            }
            m.insert("text".into(), json!(excerpt));
            m.insert("excerpt_truncated".into(), json!(partial));
            if !status {
                m.insert("offset".into(), json!(start));
                m.insert("end_offset".into(), json!(start + excerpt_len));
                m.insert("source_chars".into(), json!(total));
            }
            matches.push(Value::Object(m));
        }
        Ok(json!({
            "text": text, "chars": used, "budget_chars": budget_chars, "matches": matches,
            "truncated": truncated,
            "retrieval": {"method": method, "thread_id": self.thread, "semantic_guarantee": false},
        }))
    }
}

fn current_notes(
    conn: &Connection,
    namespace: &str,
    exclude: &[i64],
    exclude_priority: bool,
) -> StoreResult<Vec<(i64, String, String)>> {
    let mut stmt = conn.prepare(
        "SELECT seq,kind,text FROM events e
         WHERE e.namespace_id=(SELECT id FROM namespaces WHERE name=?1) AND e.kind!='redacted' AND (e.kind!='fact' OR EXISTS (
            SELECT 1 FROM facts f WHERE f.namespace_id=e.namespace_id AND f.event_id=e.id))
         AND (NOT ?2 OR (e.kind!='fact' AND NOT e.pinned))
         ORDER BY seq",
    )?;
    let rows = stmt
        .query_map(params![namespace, exclude_priority], |r| {
            Ok((r.get(0)?, r.get(1)?, r.get(2)?))
        })?
        .collect::<rusqlite::Result<Vec<(i64, String, String)>>>()?;
    Ok(rows
        .into_iter()
        .filter(|(seq, _, _)| !exclude.contains(seq))
        .collect())
}

fn opened(
    conn: &Connection,
    namespace: &str,
    thread: &str,
    exclude_notes: &[i64],
    exclude_priority: bool,
    granularity: Option<&str>,
    config: &ReaderConfig,
) -> Result<Conversation, Fault> {
    let Some((workspace, stored)) = binding(conn, namespace, thread)? else {
        return Err(StoreError::invalid("Thread is not attached to this repository").into());
    };
    let messages = exported(Path::new(&workspace), thread, None, None, config)?;
    let notes = current_notes(conn, namespace, exclude_notes, exclude_priority)?;
    Ok(Conversation::build(
        thread,
        messages,
        notes,
        granularity.unwrap_or(&stored),
    )?)
}

// ---------------------------------------------------------------------------------------------
// Operations

/// A checked-report candidate for [`latest_check`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub position: u64,
    pub recorded: String,
    pub visible: String,
}

/// The newest position whose recorded digest still matches the visible source (Lean
/// `TaskStatus.latest`).
pub fn latest_check(candidates: &[Candidate]) -> Option<u64> {
    candidates
        .iter()
        .filter(|c| c.recorded == c.visible)
        .map(|c| c.position)
        .max()
}

/// One attached-recall request.
#[derive(Clone, Debug)]
pub struct RetrieveRequest<'a> {
    pub query: &'a str,
    pub limit: i64,
    pub budget_chars: i64,
    /// The task thread. Without it, a sole binding is used.
    pub thread: Option<&'a str>,
    pub exclude_notes: &'a [i64],
    pub task_status: bool,
    /// `messages`, `passages` or `timeline`; the binding's mode by default.
    pub granularity: Option<&'a str>,
}

impl<'a> RetrieveRequest<'a> {
    pub fn new(query: &'a str, limit: i64, budget_chars: i64, thread: Option<&'a str>) -> Self {
        Self {
            query,
            limit,
            budget_chars,
            thread,
            exclude_notes: &[],
            task_status: false,
            granularity: None,
        }
    }
}

fn notice(message: &str, budget_chars: i64) -> (String, usize, bool) {
    let text = char_slice(message, 0, budget_chars.unsigned_abs() as usize).to_owned();
    let chars = char_len(&text);
    (text, chars, chars < char_len(message))
}

/// Search an attached conversation's original messages together with current notes.
pub fn retrieve(
    conn: &Connection,
    namespace: &str,
    request: &RetrieveRequest<'_>,
    config: &ReaderConfig,
) -> StoreResult<Value> {
    retrieve_with_priority_filter(conn, namespace, request, config, false)
}

pub(crate) fn retrieve_with_priority_filter(
    conn: &Connection,
    namespace: &str,
    request: &RetrieveRequest<'_>,
    config: &ReaderConfig,
    exclude_priority: bool,
) -> StoreResult<Value> {
    text_arg(request.query, "query", 16000)?;
    integer(request.limit, "limit", 1, 128)?;
    integer(request.budget_chars, "budget_chars", 0, 100_000)?;
    let options = bindings(conn, namespace)?;
    let status = request.task_status
        || (request.granularity != Some("timeline") && status_question(request.query));
    let ask_thread = || {
        let (text, chars, truncated) = notice(SELECT_THREAD, request.budget_chars);
        json!({"text": text, "chars": chars, "budget_chars": request.budget_chars, "matches": [],
            "truncated": truncated, "available_threads": options,
            "retrieval": {"method": "thread_required"}})
    };
    let thread = match request.thread {
        Some(t) => t,
        None if options.len() == 1 => options[0].as_str(),
        None => return Ok(ask_thread()),
    };
    let result = opened(
        conn,
        namespace,
        thread,
        request.exclude_notes,
        exclude_priority,
        request.granularity,
        config,
    )
    .and_then(|archive| {
        let before = archive.before_prompt(request.query)?;
        if request.thread.is_none() && status && before.is_none() {
            return Ok(ask_thread());
        }
        let mark = if status {
            archive.latest_check(conn, namespace, before)?
        } else {
            None
        };
        Ok(archive.search(
            request.query,
            request.limit,
            request.budget_chars,
            status,
            mark.as_ref(),
            before,
        )?)
    });
    match result {
        Ok(v) => Ok(v),
        Err(Fault::Store(e)) => Err(e),
        Err(Fault::Unavailable) => {
            let (text, chars, truncated) = notice(UNAVAILABLE, request.budget_chars);
            Ok(
                json!({"text": text, "chars": chars, "budget_chars": request.budget_chars,
                "matches": [], "truncated": truncated,
                "retrieval": {"method": "source_unavailable", "thread_id": thread}}),
            )
        }
    }
}

/// The latest source-checked report, or recent completed messages, of a task thread.
pub fn task_status(
    conn: &Connection,
    namespace: &str,
    thread: &str,
    query: &str,
    limit: i64,
    budget_chars: i64,
    config: &ReaderConfig,
) -> StoreResult<Value> {
    let mut request = RetrieveRequest::new(query, limit, budget_chars, Some(thread));
    request.task_status = true;
    retrieve(conn, namespace, &request, config)
}

/// Read part of an original completed message with its digest and a continuation offset.
pub fn read_task_source(
    conn: &Connection,
    namespace: &str,
    thread: &str,
    item: &str,
    offset: i64,
    budget_chars: i64,
    config: &ReaderConfig,
) -> StoreResult<Value> {
    integer(offset, "offset", 0, 1 << 53)?;
    integer(budget_chars, "budget_chars", 1, 100_000)?;
    let archive = settle(opened(conn, namespace, thread, &[], false, None, config))?;
    let (item, reference, body, role) = archive.exact(item)?;
    let total = char_len(&body);
    let offset = offset.unsigned_abs() as usize;
    if offset > total {
        return Err(StoreError::invalid("Source offset is past the end"));
    }
    let end = total.min(offset + budget_chars.unsigned_abs() as usize);
    Ok(json!({
        "thread_id": thread, "item_id": item, "ref": reference, "role": role,
        "text": char_slice(&body, offset, end), "source_sha256": fingerprint(&body),
        "source_chars": total, "next_offset": (end < total).then_some(end),
    }))
}

/// Mark a checked assistant report. Each supplied excerpt must quote that source exactly.
#[allow(clippy::too_many_arguments)]
pub fn record_task_check(
    conn: &mut Connection,
    namespace: &str,
    thread: &str,
    item: &str,
    progress: &str,
    blocker: Option<&str>,
    next_check: Option<&str>,
    config: &ReaderConfig,
) -> StoreResult<Value> {
    let archive = settle(opened(conn, namespace, thread, &[], false, None, config))?;
    let (item, _, text, role) = archive.exact(item)?;
    if role != "assistant_message" {
        return Err(StoreError::invalid(
            "A task check requires a completed assistant report",
        ));
    }
    text_arg(progress, "progress", 2000)?;
    for excerpt in [Some(progress), blocker, next_check].into_iter().flatten() {
        text_arg(excerpt, "excerpt", 2000)?;
        if !text.contains(excerpt) {
            return Err(StoreError::invalid(
                "Each supplied excerpt must occur verbatim in the original report",
            ));
        }
    }
    let check = TaskCheck {
        thread: thread.to_owned(),
        item: item.clone(),
        digest: fingerprint(&text),
        progress: progress.to_owned(),
        blocker: blocker.map(str::to_owned),
        next_check: next_check.map(str::to_owned),
    };
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    let existing = events::checks(&tx, namespace, thread)?
        .into_iter()
        .find(|c| c.item == item);
    if existing.is_some_and(|c| c != check) {
        return Err(StoreError::invalid(
            "This source already carries a different check",
        ));
    }
    events::put_check(&tx, namespace, &check)?;
    tx.commit()?;
    Ok(json!({"thread_id": thread, "item_id": item, "source_sha256": check.digest}))
}

// ---------------------------------------------------------------------------------------------
// Reply pass

/// Drop a handoff only when every clause describes transient progress.
/// Unknown prose and mixed progress/result reports remain eligible for capture.
fn progress_only(reply: &str) -> bool {
    let lower = reply.to_ascii_lowercase().replace('’', "'");
    let mut clauses = lower
        .split(['.', '!', '?', ';', ':', '\n', '—'])
        .flat_map(|line| line.split(", ").flat_map(|part| part.split(" but ")))
        .map(|part| part.trim_matches(|c: char| c.is_whitespace() || "-*#".contains(c)))
        .filter(|part| !part.is_empty());
    clauses.all(|part| {
        let part = part.strip_prefix("and ").unwrap_or(part);
        let action = ["i have ", "i've ", "i "]
            .iter()
            .find_map(|prefix| part.strip_prefix(prefix))
            .unwrap_or(part);
        let opened_pr = ["opened pr #", "opened pull request #"]
            .iter()
            .any(|prefix| action.starts_with(prefix));
        let evidence = part
            .split(|c: char| !c.is_ascii_alphanumeric())
            .any(|word| {
                (7..=40).contains(&word.len()) && word.bytes().all(|b| b.is_ascii_hexdigit())
                    || matches!(
                        word,
                        "decided"
                            | "chose"
                            | "diagnosed"
                            | "prevents"
                            | "causes"
                            | "identified"
                            | "fixed"
                            | "implemented"
                            | "merged"
                            | "committed"
                            | "passed"
                            | "failed"
                            | "delivered"
                            | "published"
                            | "verified"
                            | "completed"
                            | "finished"
                            | "resolved"
                    )
            })
            || ["root cause was", "root cause is", "found that"]
                .iter()
                .any(|marker| part.contains(marker));
        if evidence
            || (!opened_pr
                && ["pr #", "pull request #", "/pull/"]
                    .iter()
                    .any(|m| part.contains(m)))
        {
            return false;
        }
        [
            "waiting for ",
            "waiting on ",
            "still waiting",
            "i'm waiting",
            "i am waiting",
            "i'll wait",
            "i will wait",
            "i'll poll",
            "i will poll",
            "polling ",
            "status while ",
            "i'll report back",
            "i will report back",
            "i'll update you",
            "i'll update once",
            "i'll update when",
            "i'll follow up",
            "i'll resume when",
            "i'll resume once",
            "i'll continue when",
            "i'll continue once",
        ]
        .iter()
        .any(|prefix| part.starts_with(prefix))
            || opened_pr
            || (["launched ", "started ", "dispatched ", "spawned "]
                .iter()
                .any(|prefix| action.starts_with(prefix))
                && [
                    "delegate", "agent", "worker", "seat", "job", "gate", "track", "wave",
                ]
                .iter()
                .any(|w| part.contains(w)))
            || ongoing_job(part)
    })
}

fn ongoing_job(clause: &str) -> bool {
    let mut words = clause.split_whitespace().skip_while(|word| {
        matches!(*word, "the" | "all" | "both" | "remaining" | "parallel")
            || word.bytes().all(|b| b.is_ascii_digit())
    });
    let Some(subject) = words.next() else {
        return false;
    };
    if !matches!(
        subject.trim_end_matches('s'),
        "gate"
            | "seat"
            | "job"
            | "agent"
            | "delegate"
            | "worker"
            | "check"
            | "build"
            | "test"
            | "run"
            | "track"
            | "wave"
    ) {
        return false;
    }
    let state: Vec<_> = words.take(5).collect();
    matches!(
        state.as_slice(),
        ["is" | "are", "still", "running" | "polling" | "pending", ..]
            | ["is" | "are", "in", "flight" | "progress", ..]
            | ["is" | "are", "in-flight", ..]
            | ["is" | "are", "running" | "polling" | "pending", ..]
            | ["was" | "were", "launched", ..]
            | ["has" | "have", "been", "launched", ..]
    )
}

pub(crate) fn capture_reply(reply: &str) -> bool {
    reply.chars().take(HANDOFF_MIN).count() == HANDOFF_MIN && !progress_only(reply)
}

/// The ID and stripped text of the reply that ended the newest finished run.
pub fn final_reply(rows: &[Value], busy: bool) -> Option<(Value, String)> {
    let mut runs: Vec<(Value, Vec<&Value>)> = Vec::new();
    for row in rows {
        let run = row.get("run").cloned().unwrap_or(Value::Null);
        match runs.iter_mut().find(|(r, _)| *r == run) {
            Some((_, messages)) => messages.push(row),
            None => runs.push((run, vec![row])),
        }
    }
    if busy {
        runs.pop();
    }
    runs.iter().rev().find_map(|(_, messages)| {
        let reply = messages.iter().rfind(|m| {
            m.get("kind").and_then(Value::as_str) == Some("assistant_message")
                && m.get("text").is_some_and(Value::is_string)
        })?;
        if messages.iter().any(|m| truthy(m.get("active"))) {
            return None;
        }
        let text = reply.get("text").and_then(Value::as_str)?;
        Some((
            reply.get("id").cloned().unwrap_or(Value::Null),
            py_strip(text).to_owned(),
        ))
    })
}

/// Save the final reply of each lcode thread of this repository whose output changed since the
/// last pass. `save(thread, item, text)` writes one reply and returns whether it was new.
///
/// Until a pass has marked a thread, only the two newest replies are saved and the other threads
/// are marked as seen, so an existing history is not imported.
pub fn lcode_replies(
    conn: &mut Connection,
    namespace: &str,
    root: &Path,
    now_ms: i64,
    config: &ReaderConfig,
    save: &mut dyn FnMut(&str, &str, &str) -> StoreResult<bool>,
) -> StoreResult<Value> {
    let cap = config.max_bytes()?;
    let mut seen: Vec<(String, i64)> = Vec::new();
    {
        let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
        let mut last = None;
        for r in events::replies(&tx, namespace)? {
            if r.thread.is_empty() {
                last = Some(r.output_at);
            } else {
                seen.push((r.thread, r.output_at));
            }
        }
        if last.is_some_and(|l| now_ms - l < LCODE_INTERVAL_MS) {
            return Ok(json!({"saved": 0,
                "skipped": "A pass over this repository ran less than a minute ago."}));
        }
        events::put_reply(
            &tx,
            namespace,
            &ReplyTime {
                thread: String::new(),
                output_at: now_ms,
            },
        )?;
        tx.commit()?;
    }
    let mut listing = Vec::new();
    let mut command = Command::new(&config.program);
    command.current_dir(root).args(["threads", "--json"]);
    let threads: Value = match run_bounded(&mut command, config.list_timeout, cap, &mut listing)
        .map_err(|f| format!("{f:?}"))
        .and_then(|()| serde_json::from_slice(&listing).map_err(|e| e.to_string()))
    {
        Ok(v) => v,
        Err(detail) => {
            return Ok(
                json!({"saved": 0, "skipped": "The lcode thread list is unavailable.",
                "detail": char_slice(&detail, 0, 200)}),
            );
        }
    };
    let mut roots: Vec<(String, Option<PathBuf>)> = Vec::new();
    let mut changed: Vec<(i64, String, i64)> = Vec::new();
    for t in threads.as_array().map(Vec::as_slice).unwrap_or_default() {
        if !t.is_object() || !t.get("parent").is_none_or(Value::is_null) {
            continue;
        }
        let (Some(name), Some(at), Some(workspace)) = (
            t.get("thread_id")
                .and_then(Value::as_str)
                .filter(|n| !n.is_empty()),
            t.get("last_output_at").and_then(Value::as_i64),
            t.get("workspace").and_then(Value::as_str),
        ) else {
            continue;
        };
        let resolved = match roots.iter().find(|(w, _)| w == workspace) {
            Some((_, r)) => r.clone(),
            None => {
                let path = Path::new(workspace);
                let r = if config.allow_tmp || !temporary_workspace(path) {
                    git_root(path)
                } else {
                    None
                };
                roots.push((workspace.to_owned(), r.clone()));
                r
            }
        };
        // A busy thread is marked with a negative time, so it is read once more when idle.
        let state = if t.get("status").and_then(Value::as_str) == Some("idle") {
            at
        } else {
            -at
        };
        let previous = seen.iter().find(|(n, _)| n == name).map(|(_, s)| *s);
        if resolved.as_deref() == Some(root) && previous != Some(state) {
            changed.push((at, name.to_owned(), state));
        }
    }
    changed.sort_by(|a, b| b.cmp(a));
    let reads = if seen.is_empty() { 2 } else { LCODE_READS };
    let (mut saved, mut unreadable) = (0u64, 0u64);
    for (position, (output_at, name, state)) in changed.iter().enumerate() {
        if position < reads {
            let reply = match exported(root, name, None, Some(2), config) {
                Err(Fault::Unavailable) => {
                    unreadable += 1;
                    continue;
                }
                // Like the reference, malformed input means no reply; other failures propagate.
                Err(Fault::Store(e)) if is_bad_input(&e) => None,
                Err(Fault::Store(e)) => return Err(e),
                Ok(rows) => match rows.collect::<StoreResult<Vec<Value>>>() {
                    Ok(rows) => final_reply(&rows, *state < 0),
                    Err(e) if is_bad_input(&e) => None,
                    Err(e) => return Err(e),
                },
            };
            if let Some((Value::String(item), text)) = reply
                && capture_reply(&text)
                && !events::has_recent_deliberate_note(conn, namespace, *output_at)?
                && save(name, &item, &text)?
            {
                saved += 1;
            }
        } else if !seen.is_empty() {
            break;
        }
        events::put_reply(
            conn,
            namespace,
            &ReplyTime {
                thread: name.clone(),
                output_at: *state,
            },
        )?;
    }
    let mut out = json!({"saved": saved, "changed_threads": changed.len()});
    if unreadable > 0 {
        out["unreadable"] = json!(unreadable);
    }
    Ok(out)
}

#[cfg(test)]
mod capture_tests {
    use super::*;

    #[test]
    fn waiting_and_launch_announcements_are_transient() {
        for text in [
            "Waiting for the remaining 5 seats.",
            "Status while the gate runs in the background: the workers are still running.",
            "I have launched four parallel delegates, and I'm waiting for them to finish. I'll report back once the last result arrives.",
            "The gate is in flight. I'll poll again.",
            "Delegates have been launched. Workers are in progress. Polling for results.",
            "Launched three parallel tracks to investigate the issue. I'll report back once they return.",
            "Started Wave 1. The agents are running.",
            "Opened PR #37, gate is running. I'll report back when CI returns.",
        ] {
            assert!(progress_only(text), "{text}");
        }
    }

    #[test]
    fn mixed_reports_and_unknown_prose_are_retained() {
        for text in [
            "Waiting for the remaining seats. We chose a single writer.",
            "I am waiting on CI for PR #37.",
            "Waiting for the gate at 12ab9cd.",
            "The workers are still running but 23 tests passed.",
            "Status while the gate runs: the root cause was a stale lock.",
            "Waiting for review. The schema and migration are in the attached patch.",
            "The query scans the archive twice because the index omits the revision column.",
            "The result column truncates rows while a sync is in progress.",
            "I'll update the schema to store UTC timestamps.",
            "Opened PR #37 and verified that the query preserves order.",
            "Started Wave 1, but the first gate failed.",
            "Launched three parallel tracks. The root cause is a stale lock.",
        ] {
            assert!(!progress_only(text), "{text}");
        }
    }

    #[test]
    fn temporary_directory_checks_use_whole_path_components() {
        assert!(temporary_workspace(Path::new("/var/tmp/project")));
        assert!(temporary_workspace(Path::new("/example/lcode-evals/turn")));
        assert!(!temporary_workspace(Path::new(
            "/example/lcode-evals-archive/turn"
        )));
        assert!(!temporary_workspace(Path::new("/tmp-project")));
    }
}
