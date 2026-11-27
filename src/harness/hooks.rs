//! Host hook events: prompt capture into the scoped profile and final-reply capture.
//!
//! Port of the event half of the Python 0.3 `harness.py`. Only text that the host attributes to the
//! interactive user enters [`profile::interpret_turn`]. A final reply becomes a tagged note. Every
//! host gets the output its hook protocol expects, whatever happened to the event.

use crate::{
    domain::{ErrorClass, EventKind, StoreError, StoreResult},
    features::{digest::sha256_hex, unicode::casefold},
    harness::{
        attached,
        json::Node,
        profile::{self, Source, TurnRequest, is_py_space},
    },
    service::{Note, Store, StoreConfig},
};
use serde_json::{Map, Value};
use std::path::{Path, PathBuf};

/// A shorter final reply is rarely a result worth keeping.
pub const HANDOFF_MIN: usize = attached::HANDOFF_MIN;
/// A longer final reply is cut to this many characters.
pub const HANDOFF_MAX: usize = 4000;
/// Hosts recognised by their processes. Any other host states that its session is interactive.
pub const PROCESS_HOSTS: [&str; 3] = ["codex", "claude", "cursor"];
/// Events that carry the reply that ended a turn.
pub const REPLY_EVENTS: [&str; 2] = ["Stop", "afterAgentResponse"];
/// Hosts whose prompt events may carry a user instruction.
pub const PROMPT_HOSTS: [&str; 5] = ["lcode", "codex", "claude", "cursor", "omp"];
/// The profile owner every adapter shares.
pub const OWNER: &str = "local-user";
/// The largest hook event read from stdin. A larger event is ignored.
pub const MAX_EVENT_BYTES: usize = 1024 * 1024;

/// Where an adapter keeps its files: the user's home and the shared database in it.
#[derive(Clone, Debug)]
pub struct Paths {
    pub home: PathBuf,
    pub db: PathBuf,
}

impl Paths {
    pub fn new(home: PathBuf) -> Self {
        let db = home.join(".taskmem").join("memory.sqlite3");
        Self { home, db }
    }

    /// The paths of the current user, from `HOME` as Python's `Path.home()` reads it.
    pub fn from_env() -> StoreResult<Self> {
        std::env::home_dir()
            .map(Self::new)
            .ok_or_else(|| StoreError::invalid("could not resolve the home directory"))
    }

    pub fn open(&self, namespace: &str, owner: Option<&str>) -> StoreResult<Store> {
        let mut config = StoreConfig::new(&self.db, namespace);
        config.profile_owner = owner.map(str::to_owned);
        Store::open(config)
    }
}

/// The evidence namespace of a repository root: `git-` and the SHA-256 of the root's bytes.
pub fn namespace(root: &Path) -> String {
    format!("git-{}", sha256_hex(root.as_os_str().as_encoded_bytes()))
}

/// The optional `~/.taskmem/repositories.json` map from canonical Git roots to repository IDs.
pub fn repository_aliases(home: &Path) -> StoreResult<Map<String, Value>> {
    let config = home.join(".taskmem").join("repositories.json");
    if !config.is_file() {
        return Ok(Map::new());
    }
    let parsed = parse_json(&std::fs::read(config)?)?;
    let Value::Object(aliases) = parsed else {
        return Err(StoreError::invalid("Invalid TaskMem repository aliases"));
    };
    if aliases.values().any(|v| !v.is_string()) {
        return Err(StoreError::invalid("Invalid TaskMem repository aliases"));
    }
    let mut folded: Vec<String> = aliases
        .values()
        .filter_map(Value::as_str)
        .map(casefold)
        .collect();
    folded.sort();
    folded.dedup();
    if folded.len() != aliases.len() {
        return Err(StoreError::invalid("Ambiguous TaskMem repository aliases"));
    }
    Ok(aliases)
}

/// The repository ID of a root and every known ID, sorted.
pub fn repository_settings(
    home: &Path,
    root: Option<&Path>,
) -> StoreResult<(Option<String>, Vec<String>)> {
    let aliases = repository_aliases(home)?;
    let mut known: Vec<String> = aliases
        .values()
        .filter_map(Value::as_str)
        .map(str::to_owned)
        .collect();
    known.sort();
    let repo = root.map(|root| {
        let text = root.to_string_lossy();
        aliases
            .get(text.as_ref())
            .and_then(Value::as_str)
            .map_or_else(|| text.into_owned(), str::to_owned)
    });
    Ok((repo, known))
}

/// Parse a JSON document as Python's `json.loads` reads bytes, naming Python's error type.
pub fn parse_json(raw: &[u8]) -> StoreResult<Value> {
    let raw = raw.strip_prefix(b"\xef\xbb\xbf").unwrap_or(raw);
    let text = std::str::from_utf8(raw)
        .map_err(|e| StoreError::new(ErrorClass::Invalid, "UnicodeDecodeError", e.to_string()))?;
    serde_json::from_str(text)
        .map_err(|e| StoreError::new(ErrorClass::Invalid, "JSONDecodeError", e.to_string()))
}

// ---------------------------------------------------------------------------------------------
// Interactive sessions

/// One ancestor process: its arguments and its controlling terminal number.
#[derive(Clone, Debug)]
pub struct Process {
    pub args: Vec<String>,
    pub tty: i64,
}

/// Flags that mark delegated, RPC, SDK and print-mode sessions of a recognised host.
const NON_INTERACTIVE: [&str; 9] = [
    "-p",
    "--print",
    "--headless",
    "--acp",
    "acp",
    "exec",
    "app-server",
    "--sdk-url",
    "--output-format",
];

/// Whether the ancestor chain, nearest first, runs `host` interactively on a terminal.
///
/// `None` is an ancestor that could not be read, which rejects the session. An lcode CLI anywhere
/// in the chain rejects it too: lcode delivers its own prompts and replies.
pub fn interactive_host(host: &str, ancestors: impl IntoIterator<Item = Option<Process>>) -> bool {
    let mut interactive = false;
    for process in ancestors {
        let Some(Process { args, tty }) = process else {
            return false;
        };
        if args
            .iter()
            .take(6)
            .any(|a| a.ends_with("/lcode/packages/cli/src/main.ts"))
        {
            return false;
        }
        let first = args.first().map_or("", String::as_str);
        let program = Path::new(first)
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_default();
        let matches = program == host
            || (host == "claude" && first.contains("/share/claude/versions/"))
            || (host == "cursor"
                && (program == "agent"
                    || program == "cursor-agent"
                    || args
                        .iter()
                        .take(3)
                        .any(|a| a.contains("/cursor-agent/versions/"))));
        if matches {
            if args
                .iter()
                .skip(1)
                .any(|a| NON_INTERACTIVE.contains(&a.split('=').next().unwrap_or_default()))
            {
                return false;
            }
            interactive = interactive || tty != 0;
        }
    }
    interactive
}

/// Exclude delegated, RPC, SDK and print-mode prompts from automatic writes. Linux only.
pub fn standalone_terminal(host: &str) -> bool {
    #[cfg(target_os = "linux")]
    {
        interactive_host(host, LinuxAncestors::new())
    }
    #[cfg(not(target_os = "linux"))]
    {
        let _ = host;
        false
    }
}

/// The ancestors of this process from `/proc`, nearest first, ending before PID 1.
#[cfg(target_os = "linux")]
struct LinuxAncestors {
    pid: i64,
    failed: bool,
}

#[cfg(target_os = "linux")]
impl LinuxAncestors {
    fn new() -> Self {
        Self {
            pid: i64::from(std::os::unix::process::parent_id()),
            failed: false,
        }
    }

    fn read(pid: i64) -> Option<(Process, i64)> {
        let proc = PathBuf::from("/proc").join(pid.to_string());
        let raw = std::fs::read(proc.join("cmdline")).ok()?;
        let text = String::from_utf8_lossy(&raw);
        let args = text
            .trim_end_matches('\0')
            .split('\0')
            .map(str::to_owned)
            .collect();
        let stat = std::fs::read_to_string(proc.join("stat")).ok()?;
        let (_, tail) = stat.rsplit_once(')')?;
        let fields: Vec<&str> = tail.split_whitespace().collect();
        let parent = fields.get(1)?.parse().ok()?;
        let tty = fields.get(4)?.parse().ok()?;
        Some((Process { args, tty }, parent))
    }
}

#[cfg(target_os = "linux")]
impl Iterator for LinuxAncestors {
    type Item = Option<Process>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.failed || self.pid <= 1 {
            return None;
        }
        match Self::read(self.pid) {
            Some((process, parent)) => {
                self.pid = parent;
                Some(Some(process))
            }
            None => {
                self.failed = true;
                Some(None)
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------
// Events

fn text<'a>(event: &'a Map<String, Value>, key: &str) -> Option<&'a str> {
    event.get(key).and_then(Value::as_str)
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

fn blank(s: &str) -> bool {
    s.chars().all(is_py_space)
}

fn strip(s: &str) -> &str {
    s.trim_matches(is_py_space)
}

/// The single workspace root of a Cursor event.
fn cursor_root(event: &Map<String, Value>) -> Option<&Value> {
    match event.get("workspace_roots") {
        Some(Value::Array(roots)) if roots.len() == 1 => roots.first(),
        _ => None,
    }
}

fn subagent(event: &Map<String, Value>) -> bool {
    truthy(event.get("agent_id")) || truthy(event.get("agent_type"))
}

/// The repository root of an event's working directory.
fn event_root(cwd: &str) -> StoreResult<Option<PathBuf>> {
    if cwd.contains('\0') {
        return Err(StoreError::invalid("embedded null byte"));
    }
    Ok(attached::git_root(Path::new(cwd)))
}

/// Interpret a prompt-submit event. `None` when the event is not an interactive user prompt.
pub fn capture(
    host: &str,
    event: &Map<String, Value>,
    paths: &Paths,
) -> StoreResult<Option<Value>> {
    let (cwd, session, turn, name) = if host == "cursor" {
        let Some(root) = cursor_root(event) else {
            return Ok(None);
        };
        (
            root.as_str(),
            text(event, "conversation_id"),
            text(event, "generation_id"),
            "beforeSubmitPrompt",
        )
    } else {
        let turn = if host == "claude" {
            "prompt_id"
        } else {
            "turn_id"
        };
        (
            text(event, "cwd"),
            text(event, "session_id"),
            text(event, turn),
            "UserPromptSubmit",
        )
    };
    let prompt = text(event, "prompt");
    if text(event, "hook_event_name") != Some(name) || subagent(event) {
        return Ok(None);
    }
    let (Some(prompt), Some(session), Some(turn), Some(cwd)) = (prompt, session, turn, cwd) else {
        return Ok(None);
    };
    if [prompt, session, turn, cwd].into_iter().any(blank) {
        return Ok(None);
    }
    if host == "omp" && text(event, "source") != Some("interactive") {
        return Ok(None);
    }
    if PROCESS_HOSTS.contains(&host) && !standalone_terminal(host) {
        return Ok(None);
    }
    let Some(root) = event_root(cwd)? else {
        return Ok(None);
    };
    let (repo, known) = repository_settings(&paths.home, Some(&root))?;
    let mut store = paths.open(&namespace(&root), Some(OWNER))?;
    let request = TurnRequest {
        known,
        ignore_unrecognized: true,
        ..TurnRequest::new(repo.unwrap_or_default(), prompt, Source::Direct)
    };
    let owner = store.profile_owner().to_owned();
    let conversation = format!("{host}/{session}");
    profile::interpret_turn(store.raw_conn_mut(), &owner, &conversation, turn, &request).map(Some)
}

/// Store one final reply as a tagged note. A retry of the same turn stores nothing new.
pub fn save_reply(
    store: &mut Store,
    origin: &str,
    host: &str,
    session: &str,
    turn: &str,
    text: &str,
    keep_end: bool,
) -> StoreResult<Value> {
    let length = text.chars().count();
    let text = if length > HANDOFF_MAX {
        let cut = format!("[truncated; the reply had {length} characters]");
        if keep_end {
            let tail: String = text.chars().skip(length - HANDOFF_MAX).collect();
            format!("{cut} … {tail}")
        } else {
            let head: String = text.chars().take(HANDOFF_MAX).collect();
            format!("{head} … {cut}")
        }
    } else {
        text.to_owned()
    };
    store.note(&Note {
        text: format!("Automatically captured final reply of {origin}:\n{text}"),
        kind: EventKind::Note,
        key: None,
        source: Some(format!("{host}/{session}")),
        tags: vec!["handoff".into(), "auto".into()],
        pin: false,
        event_time: None,
        idempotency_key: Some(format!("handoff/{host}/{session}/{turn}")),
    })
}

/// Save the reply that ended an interactive turn, so a later session can wake to it.
pub fn handoff(
    host: &str,
    event: &Map<String, Value>,
    paths: &Paths,
) -> StoreResult<Option<Value>> {
    let (reply, session, cwd, turn) = if host == "cursor" {
        let root = cursor_root(event);
        if text(event, "hook_event_name") != Some("afterAgentResponse") || root.is_none() {
            return Ok(None);
        }
        (
            text(event, "text"),
            text(event, "conversation_id"),
            root.and_then(Value::as_str),
            text(event, "generation_id"),
        )
    } else {
        if text(event, "hook_event_name") != Some("Stop") || truthy(event.get("stop_hook_active")) {
            return Ok(None);
        }
        (
            text(event, "last_assistant_message"),
            text(event, "session_id"),
            text(event, "cwd"),
            text(event, "turn_id"),
        )
    };
    if subagent(event) {
        return Ok(None);
    }
    let (Some(reply), Some(session), Some(cwd)) = (reply, session, cwd) else {
        return Ok(None);
    };
    if [reply, session, cwd].into_iter().any(blank) {
        return Ok(None);
    }
    let reply = strip(reply);
    if reply.chars().count() < HANDOFF_MIN {
        return Ok(None);
    }
    let interactive = if PROCESS_HOSTS.contains(&host) {
        standalone_terminal(host)
    } else {
        text(event, "source") == Some("interactive")
    };
    if !interactive {
        return Ok(None);
    }
    let Some(root) = event_root(cwd)? else {
        return Ok(None);
    };
    // A host that does not name the turn is retried with the same reply text.
    let turn = match turn {
        Some(t) if !blank(t) => t.to_owned(),
        _ => sha256_hex(reply.as_bytes())[..16].to_owned(),
    };
    let mut store = paths.open(&namespace(&root), Some(OWNER))?;
    // Cursor sends all assistant text of the turn in one string. The final message is at its end.
    save_reply(
        &mut store,
        &format!("an interactive {host} turn"),
        host,
        session,
        &turn,
        reply,
        host == "cursor",
    )
    .map(Some)
}

/// The text a prompt hook shows the agent for an interpreted turn.
pub fn context(result: Option<&Value>, include_profile: bool) -> String {
    let Some(result) = result.filter(|r| r.as_object().is_some_and(|o| !o.is_empty())) else {
        return String::new();
    };
    if truthy(result.get("duplicate")) {
        return String::new();
    }
    let decision = &result["decision"];
    let kind = decision["kind"].as_str().unwrap_or_default();
    if kind == "choose_scope" {
        return decision["question"].as_str().unwrap_or_default().to_owned();
    }
    let p = &result["profile"];
    let shown = || Node::from(p).dumps(false);
    if kind == "accepted" {
        return format!("TaskMem saved the instruction. {}", shown());
    }
    let reason = decision["reason"].as_str().unwrap_or_default();
    if kind == "clarify" && reason != "wording" {
        return format!("TaskMem needs clarification about {reason}.");
    }
    let style = p["style"].as_str().is_some_and(|s| !s.is_empty());
    let checks = p["review_checks"].as_array().is_some_and(|c| !c.is_empty());
    let standing = ["push", "commit"]
        .iter()
        .any(|k| p[*k].as_str() != Some("unspecified"));
    if include_profile && (style || checks || standing) {
        return format!(
            "TaskMem user profile (existing host permissions apply): {}",
            shown()
        );
    }
    String::new()
}

/// What a hook invocation prints.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HookOutput {
    pub stdout: String,
    pub stderr: String,
}

/// Handle one hook event for `host`. `input` is what the host piped, at most one byte past
/// [`MAX_EVENT_BYTES`]. A failure never changes the host-facing output, only adds a diagnostic.
pub fn hook(host: &str, input: &[u8], paths: &Paths) -> HookOutput {
    let mut note = String::new();
    let mut failure = None;
    if input.len() <= MAX_EVENT_BYTES {
        match parse_json(input) {
            Err(e) => failure = Some(e),
            Ok(Value::Object(event)) => {
                let name = event.get("hook_event_name");
                if REPLY_EVENTS
                    .iter()
                    .any(|r| name.and_then(Value::as_str) == Some(r))
                {
                    match handoff(host, &event, paths) {
                        Err(e) => failure = Some(e),
                        // Codex and Claude Code read a Stop hook's stdout as a decision.
                        Ok(_) if host != "cursor" => return HookOutput::default(),
                        Ok(_) => {}
                    }
                } else if PROMPT_HOSTS.contains(&host) {
                    match capture(host, &event, paths) {
                        Ok(result) => {
                            note = context(result.as_ref(), host == "codex" || host == "claude");
                        }
                        Err(e) => failure = Some(e),
                    }
                }
            }
            Ok(_) => {}
        }
    }
    let stderr = failure.map_or_else(String::new, |e| {
        format!("TaskMem hook unavailable ({})\n", e.cli_type)
    });
    let stdout = if host == "cursor" {
        "{\"continue\":true}\n".to_owned()
    } else if host == "lcode" || host == "omp" {
        format!("{note}\n")
    } else if note.is_empty() {
        String::new()
    } else {
        let inner = Node::Object(vec![
            ("hookEventName".into(), Node::str("UserPromptSubmit")),
            ("additionalContext".into(), Node::String(note)),
        ]);
        let wrapped = Node::Object(vec![("hookSpecificOutput".into(), inner)]);
        format!("{}\n", wrapped.dumps(true))
    };
    HookOutput { stdout, stderr }
}

/// Start a detached reply pass when this repository already saves lcode replies.
///
/// It never touches stdio. The child is this executable run from its own directory.
pub fn refresh_lcode_replies(root: &Path, paths: &Paths) {
    let enabled = paths
        .open(&namespace(root), None)
        .and_then(|store| {
            Ok(
                crate::storage::events::replies(store.raw_conn(), store.namespace())?
                    .iter()
                    .any(|r| r.thread.is_empty()),
            )
        })
        .unwrap_or(false);
    if !enabled {
        return;
    }
    let Ok(exe) = std::env::current_exe() else {
        return;
    };
    let mut command = std::process::Command::new(&exe);
    command
        .arg("lcode-replies")
        .arg(root)
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    if let Some(dir) = exe.parent() {
        command.current_dir(dir);
    }
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(&mut command, 0);
    if let Ok(mut child) = command.spawn() {
        std::thread::spawn(move || child.wait());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn proc(args: &[&str], tty: i64) -> Option<Process> {
        Some(Process {
            args: args.iter().map(|a| (*a).to_owned()).collect(),
            tty,
        })
    }

    #[test]
    fn interactive_host_follows_the_python_rule() {
        let shell = proc(&["/bin/zsh"], 34816);
        assert!(interactive_host(
            "claude",
            [proc(&["/usr/bin/claude"], 34816), shell.clone()]
        ));
        assert!(interactive_host(
            "claude",
            [
                proc(&["node", "/x/share/claude/versions/2.0/cli.js"], 0),
                proc(&["claude"], 1)
            ]
        ));
        // A host without a terminal, a print-mode host, an unreadable ancestor, or lcode above.
        assert!(!interactive_host(
            "claude",
            [proc(&["claude"], 0), shell.clone()]
        ));
        assert!(!interactive_host(
            "claude",
            [proc(&["claude", "-p", "x"], 1)]
        ));
        assert!(!interactive_host("codex", [proc(&["codex", "exec"], 1)]));
        assert!(!interactive_host(
            "claude",
            [proc(&["claude", "--output-format=json"], 1)]
        ));
        assert!(!interactive_host("claude", [proc(&["claude"], 1), None]));
        assert!(!interactive_host(
            "claude",
            [
                proc(&["claude"], 1),
                proc(&["bun", "/h/lcode/packages/cli/src/main.ts"], 1)
            ]
        ));
        assert!(interactive_host(
            "cursor",
            [proc(&["/opt/cursor-agent"], 3)]
        ));
        assert!(interactive_host("cursor", [proc(&["agent"], 3)]));
        assert!(interactive_host(
            "cursor",
            [proc(
                &["node", "/h/.local/share/cursor-agent/versions/1/index.js"],
                3
            )]
        ));
        assert!(!interactive_host("codex", [proc(&["claude"], 3)]));
        assert!(!interactive_host("codex", std::iter::empty()));
    }

    #[test]
    fn context_follows_the_decision() {
        let profile = json!({"commit": "unspecified", "push": "granted",
            "repository": "R", "review_checks": [], "style": null});
        let accepted =
            json!({"duplicate": false, "decision": {"kind": "accepted"}, "profile": profile});
        assert_eq!(
            context(Some(&accepted), false),
            "TaskMem saved the instruction. {\"commit\": \"unspecified\", \"push\": \"granted\", \"repository\": \"R\", \"review_checks\": [], \"style\": null}"
        );
        let reported =
            json!({"duplicate": false, "decision": {"kind": "reported"}, "profile": profile});
        assert!(context(Some(&reported), true).starts_with("TaskMem user profile"));
        assert_eq!(context(Some(&reported), false), "");
        let duplicate = json!({"duplicate": true, "decision": {"kind": "duplicate"}});
        assert_eq!(context(Some(&duplicate), true), "");
        let clarify = json!({"duplicate": false, "decision": {"kind": "clarify", "reason": "scope"}, "profile": profile});
        assert_eq!(
            context(Some(&clarify), true),
            "TaskMem needs clarification about scope."
        );
        assert_eq!(context(None, true), "");
    }

    #[test]
    fn namespace_hashes_the_root_bytes() {
        assert_eq!(
            namespace(Path::new("/r")),
            format!("git-{}", sha256_hex(b"/r"))
        );
    }
}
