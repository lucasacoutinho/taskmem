//! Install and uninstall the TaskMem hooks of Claude Code, Codex, Cursor Agent and Oh My Pi.
//!
//! An install edits only the hook entries that run this harness for that host: a command of
//! exactly two words, a `taskmem-harness` executable and the host name. Every other setting and
//! hook keeps its place and value. A file is rewritten only when its content changes, after a
//! backup, through a temporary file in the same directory. A dry run reports the same plan and
//! writes nothing.

use crate::{
    domain::{StoreError, StoreResult},
    harness::json::Node,
};
use serde::Serialize;
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
};

/// Hosts with an installer, in report order.
pub const HOSTS: [&str; 4] = ["claude", "codex", "cursor", "omp"];
/// The Oh My Pi extension that forwards interactive input and final replies.
pub const OMP_TEMPLATE: &str = include_str!("../../integrations/omp-taskmem.ts");
const OMP_HARNESS_LINE: &str = "const harness = ";
/// Seconds a Claude Code or Codex hook may run.
const HOOK_TIMEOUT: u64 = 10;

fn invalid(message: String) -> StoreError {
    StoreError::invalid(message)
}

/// The configuration file of a host under `home`.
pub fn target(host: &str, home: &Path) -> PathBuf {
    let dir = |var: &str, default: &str| {
        std::env::var_os(var)
            .filter(|v| !v.is_empty())
            .map_or_else(|| home.join(default), PathBuf::from)
    };
    match host {
        "claude" => dir("CLAUDE_CONFIG_DIR", ".claude").join("settings.json"),
        "codex" => dir("CODEX_HOME", ".codex").join("hooks.json"),
        "cursor" => home.join(".cursor").join("hooks.json"),
        _ => home
            .join(".omp")
            .join("agent")
            .join("extensions")
            .join("taskmem.ts"),
    }
}

/// The hook events a host sends to the harness.
fn events(host: &str) -> [&'static str; 2] {
    if host == "cursor" {
        ["beforeSubmitPrompt", "afterAgentResponse"]
    } else {
        ["UserPromptSubmit", "Stop"]
    }
}

/// A POSIX shell word for a path.
pub fn shell_quote(text: &str) -> String {
    let plain = !text.is_empty()
        && text
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "_./+-".contains(c));
    if plain {
        text.to_owned()
    } else {
        format!("'{}'", text.replace('\'', "'\\''"))
    }
}

/// Split a command line into words as a POSIX shell would, without expansions.
/// `None` when a quote is not closed.
fn shell_words(line: &str) -> Option<Vec<String>> {
    let mut words = Vec::new();
    let mut word: Option<String> = None;
    let mut chars = line.chars();
    while let Some(c) = chars.next() {
        match c {
            ' ' | '\t' | '\n' => {
                if let Some(w) = word.take() {
                    words.push(w);
                }
            }
            '\'' => {
                let w = word.get_or_insert_with(String::new);
                loop {
                    match chars.next()? {
                        '\'' => break,
                        c => w.push(c),
                    }
                }
            }
            '"' => {
                let w = word.get_or_insert_with(String::new);
                loop {
                    match chars.next()? {
                        '"' => break,
                        '\\' => {
                            let c = chars.next()?;
                            if !"$`\"\\\n".contains(c) {
                                w.push('\\');
                            }
                            w.push(c);
                        }
                        c => w.push(c),
                    }
                }
            }
            '\\' => {
                let c = chars.next()?;
                word.get_or_insert_with(String::new).push(c);
            }
            c => word.get_or_insert_with(String::new).push(c),
        }
    }
    words.extend(word);
    Some(words)
}

/// Whether a hook command runs this harness for `host`.
pub fn owned_command(command: &str, host: &str) -> bool {
    // An unquoted drive or UNC path in a native Windows command has literal backslashes.
    // Quoted legacy commands (including POSIX single quotes) still use the shell parser.
    let command = command.trim();
    let native = command.starts_with(r"\\") || command.as_bytes().get(1..3) == Some(br":\");
    let words = if native {
        if command.contains(['&', '|', ';', '<', '>', '`', '$', '^']) {
            return false;
        }
        command.split_whitespace().map(str::to_owned).collect()
    } else if let Some(words) = shell_words(command) {
        words
    } else {
        return false;
    };
    let [program, name] = words.as_slice() else {
        return false;
    };
    let base = program.rsplit(['/', '\\']).next().unwrap_or_default();
    (base == "taskmem-harness" || base.eq_ignore_ascii_case("taskmem-harness.exe")) && name == host
}

fn owned_hook(hook: &Node, host: &str) -> bool {
    hook.get("command")
        .and_then(Node::as_str)
        .is_some_and(|c| owned_command(c, host))
}

/// The commands of the owned hooks of one event, in order.
fn owned_commands(list: Option<&Node>, host: &str) -> Vec<String> {
    let Some(Node::Array(entries)) = list else {
        return Vec::new();
    };
    let hooks: Vec<&Node> = if host == "cursor" {
        entries.iter().collect()
    } else {
        entries
            .iter()
            .filter_map(|g| match g.get("hooks") {
                Some(Node::Array(h)) => Some(h),
                _ => None,
            })
            .flatten()
            .collect()
    };
    hooks
        .into_iter()
        .filter(|h| owned_hook(h, host))
        .filter_map(|h| h.get("command").and_then(Node::as_str).map(str::to_owned))
        .collect()
}

/// Remove owned hooks from one event. With `keep`, the first one stays and runs `keep`.
/// A group that the removal empties is dropped unless it holds settings besides its matcher.
fn edit_event(list: &mut Vec<Node>, host: &str, keep: Option<&str>) {
    let mut kept = keep.is_none();
    let mut claim = |hook: &mut Node| -> bool {
        if !owned_hook(hook, host) {
            return true;
        }
        if kept {
            return false;
        }
        kept = true;
        if let Some(command) = keep {
            hook.set("command", Node::str(command));
        }
        true
    };
    if host == "cursor" {
        list.retain_mut(&mut claim);
    } else {
        list.retain_mut(|group| {
            let Some(Node::Array(hooks)) = group.get_mut("hooks") else {
                return true;
            };
            let before = hooks.len();
            hooks.retain_mut(&mut claim);
            let emptied = before > 0 && hooks.is_empty();
            let bare = matches!(group, Node::Object(pairs)
                if pairs.iter().all(|(k, _)| k == "hooks" || k == "matcher"));
            !(emptied && bare)
        });
    }
    if !kept && let Some(command) = keep {
        list.push(if host == "cursor" {
            Node::Object(vec![("command".into(), Node::str(command))])
        } else {
            let hook = Node::Object(vec![
                ("type".into(), Node::str("command")),
                ("command".into(), Node::str(command)),
                ("timeout".into(), Node::Number(HOOK_TIMEOUT.into())),
            ]);
            Node::Object(vec![("hooks".into(), Node::Array(vec![hook]))])
        });
    }
}

/// Check the shape of a host's settings before any edit.
fn check_settings(root: &Node, host: &str, path: &Path) -> StoreResult<()> {
    let wrong = |what: &str| invalid(format!("{}: {what}; it was left unchanged", path.display()));
    if !matches!(root, Node::Object(_)) {
        return Err(wrong("the settings are not a JSON object"));
    }
    match root.get("hooks") {
        None | Some(Node::Object(_)) => {}
        Some(_) => return Err(wrong("\"hooks\" is not an object")),
    }
    for event in events(host) {
        match root.get("hooks").and_then(|h| h.get(event)) {
            None | Some(Node::Array(_)) => {}
            Some(_) => return Err(wrong(&format!("\"hooks.{event}\" is not an array"))),
        }
    }
    Ok(())
}

/// The edited settings of a host. `command` installs; `None` uninstalls.
fn edit_settings(root: &mut Node, host: &str, command: Option<&str>) {
    let events = events(host);
    if command.is_some() && root.get("hooks").is_none() {
        root.set("hooks", Node::Object(Vec::new()));
    }
    let Some(hooks) = root.get_mut("hooks") else {
        return;
    };
    let mut removed = false;
    for event in events {
        if command.is_some() && hooks.get(event).is_none() {
            hooks.set(event, Node::Array(Vec::new()));
        }
        let before = owned_commands(hooks.get(event), host).len();
        let Some(Node::Array(list)) = hooks.get_mut(event) else {
            continue;
        };
        edit_event(list, host, command);
        if command.is_none() && before > 0 {
            removed = true;
            if list.is_empty() {
                hooks.remove(event);
            }
        }
    }
    if removed && matches!(hooks, Node::Object(pairs) if pairs.is_empty()) {
        root.remove("hooks");
    }
}

fn status(root: &Node, host: &str, command: Option<&str>) -> &'static str {
    let found: Vec<Vec<String>> = events(host)
        .iter()
        .map(|e| owned_commands(root.get("hooks").and_then(|h| h.get(e)), host))
        .collect();
    if found.iter().all(Vec::is_empty) {
        "absent"
    } else if found
        .iter()
        .all(|c| c.len() == 1 && command.is_none_or(|cmd| c[0] == cmd))
    {
        "installed"
    } else {
        "outdated"
    }
}

/// The leading whitespace of the first indented line, used to keep a file's indentation.
fn indentation(text: &str) -> String {
    text.lines()
        .skip(1)
        .map(|l| &l[..l.len() - l.trim_start_matches([' ', '\t']).len()])
        .find(|w| !w.is_empty())
        .unwrap_or("  ")
        .to_owned()
}

fn render(root: &Node, indent: &str, newline: bool) -> Vec<u8> {
    let mut out = Vec::new();
    let formatter = serde_json::ser::PrettyFormatter::with_indent(indent.as_bytes());
    let mut serializer = serde_json::Serializer::with_formatter(&mut out, formatter);
    root.serialize(&mut serializer)
        .expect("a node always serializes");
    if newline {
        out.push(b'\n');
    }
    out
}

/// The Oh My Pi extension with its harness path.
pub fn omp_extension(executable: &str) -> String {
    let path = Node::str(executable).dumps(false);
    OMP_TEMPLATE
        .lines()
        .map(|line| {
            if line.starts_with(OMP_HARNESS_LINE) {
                format!("{OMP_HARNESS_LINE}{path};")
            } else {
                line.to_owned()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
        + if OMP_TEMPLATE.ends_with('\n') {
            "\n"
        } else {
            ""
        }
}

/// Whether an extension file is a TaskMem extension with any harness path.
fn omp_owned(text: &str) -> bool {
    let body = |t: &str| -> Vec<String> {
        t.lines()
            .filter(|l| !l.starts_with(OMP_HARNESS_LINE))
            .map(|l| l.trim_end().to_owned())
            .collect()
    };
    let harness = |t: &str| {
        t.lines()
            .filter(|l| l.starts_with(OMP_HARNESS_LINE))
            .count()
    };
    harness(text) == 1 && body(text) == body(OMP_TEMPLATE)
}

/// One host's planned change.
struct Plan {
    host: &'static str,
    path: PathBuf,
    status: &'static str,
    original: Option<Vec<u8>>,
    /// The new content. `None` keeps the file; an empty change with `remove` deletes it.
    content: Option<Vec<u8>>,
    remove: bool,
}

impl Plan {
    fn changed(&self) -> bool {
        self.remove || self.content.is_some()
    }
}

/// The file a write lands on: the target of a symbolic link, or the path itself.
fn resolve(path: &Path) -> StoreResult<PathBuf> {
    match fs::symlink_metadata(path) {
        Ok(m) if m.file_type().is_symlink() => fs::canonicalize(path)
            .map_err(|_| invalid(format!("{} is a broken symbolic link", path.display()))),
        Ok(m) if !m.is_file() => Err(invalid(format!("{} is not a file", path.display()))),
        _ => Ok(path.to_owned()),
    }
}

fn read(path: &Path) -> StoreResult<Option<Vec<u8>>> {
    match fs::read(path) {
        Ok(b) => Ok(Some(b)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(invalid(format!("{}: {e}", path.display()))),
    }
}

fn plan(host: &'static str, home: &Path, executable: Option<&str>) -> StoreResult<Plan> {
    let path = resolve(&target(host, home))?;
    let original = read(&path)?;
    let mut plan = Plan {
        host,
        path,
        status: "absent",
        original,
        content: None,
        remove: false,
    };
    if host == "omp" {
        let Some(old) = &plan.original else {
            plan.content = executable.map(|e| omp_extension(e).into_bytes());
            return Ok(plan);
        };
        let text = String::from_utf8_lossy(old);
        if !omp_owned(&text) {
            return Err(invalid(format!(
                "{} exists and was not installed by TaskMem; it was left unchanged",
                plan.path.display()
            )));
        }
        match executable {
            Some(e) => {
                let new = omp_extension(e);
                plan.status = if text == new { "installed" } else { "outdated" };
                plan.content = (text != new).then(|| new.into_bytes());
            }
            None => {
                plan.status = "installed";
                plan.remove = true;
            }
        }
        return Ok(plan);
    }
    let command = executable.map(|e| format!("{} {host}", shell_quote(e)));
    let (mut root, indent, newline) = match &plan.original {
        Some(raw) => {
            let root = Node::parse(raw).map_err(|e| {
                invalid(format!(
                    "{}: not valid JSON ({e}); it was left unchanged",
                    plan.path.display()
                ))
            })?;
            let text = String::from_utf8_lossy(raw);
            (root, indentation(&text), text.ends_with('\n'))
        }
        None if command.is_none() => return Ok(plan),
        None if host == "cursor" => (
            Node::Object(vec![("version".into(), Node::Number(1.into()))]),
            "  ".to_owned(),
            true,
        ),
        None => (Node::Object(Vec::new()), "  ".to_owned(), true),
    };
    check_settings(&root, host, &plan.path)?;
    plan.status = status(&root, host, command.as_deref());
    let before = root.clone();
    edit_settings(&mut root, host, command.as_deref());
    if plan.original.is_none() || root != before {
        plan.content = Some(render(&root, &indent, newline));
    }
    Ok(plan)
}

fn now_ms() -> u128 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_millis())
}

#[cfg(unix)]
fn private(options: &mut fs::OpenOptions, mode: u32) {
    std::os::unix::fs::OpenOptionsExt::mode(options, mode);
}

#[cfg(not(unix))]
fn private(_: &mut fs::OpenOptions, _: u32) {}

/// Copy the current file to `~/.taskmem/backups/hooks` before it changes.
fn backup(plan: &Plan, home: &Path, old: &[u8]) -> StoreResult<PathBuf> {
    let dir = home.join(".taskmem").join("backups").join("hooks");
    let mut builder = fs::DirBuilder::new();
    builder.recursive(true);
    #[cfg(unix)]
    std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
    builder.create(&dir)?;
    let name = plan
        .path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let path = dir.join(format!("{}-{}-{name}", plan.host, now_ms()));
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    private(&mut options, 0o600);
    let mut file = options.open(&path)?;
    file.write_all(old)?;
    file.sync_all()?;
    Ok(path)
}

fn apply(plan: &Plan, home: &Path) -> StoreResult<Option<PathBuf>> {
    let unchanged = || -> StoreResult<()> {
        if read(&plan.path)? != plan.original {
            return Err(invalid(format!(
                "{} changed during the install; run it again",
                plan.path.display()
            )));
        }
        Ok(())
    };
    let saved = match &plan.original {
        Some(old) => Some(backup(plan, home, old)?),
        None => None,
    };
    if plan.remove {
        unchanged()?;
        fs::remove_file(&plan.path)?;
        return Ok(saved);
    }
    let Some(content) = &plan.content else {
        return Ok(saved);
    };
    let dir = plan
        .path
        .parent()
        .ok_or_else(|| invalid(format!("{} has no directory", plan.path.display())))?;
    fs::create_dir_all(dir)?;
    let name = plan
        .path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default();
    let temp = dir.join(format!(".{name}.taskmem-{}.tmp", std::process::id()));
    let written = (|| -> StoreResult<()> {
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&temp)?;
        if plan.original.is_some() {
            file.set_permissions(fs::metadata(&plan.path)?.permissions())?;
        }
        file.write_all(content)?;
        file.sync_all()?;
        unchanged()?;
        fs::rename(&temp, &plan.path)?;
        Ok(())
    })();
    if written.is_err() {
        let _ = fs::remove_file(&temp);
    }
    written.map(|()| saved)
}

/// Run `install` or `uninstall` with its arguments: host names or `all`, `--dry-run`, and for
/// an install `--command PATH`, the absolute path of the harness (this executable by default).
pub fn run(install: bool, args: &[&str], home: &Path) -> StoreResult<Node> {
    let mut hosts: Vec<&'static str> = Vec::new();
    let mut dry_run = false;
    let mut executable: Option<String> = None;
    let mut rest = args.iter();
    while let Some(arg) = rest.next() {
        match *arg {
            "--dry-run" => dry_run = true,
            "--command" if install => {
                let path = rest
                    .next()
                    .ok_or_else(|| StoreError::invalid("--command needs a path"))?;
                executable = Some((*path).to_owned());
            }
            "all" => hosts.extend(HOSTS),
            name => match HOSTS.iter().find(|h| **h == name) {
                Some(h) => hosts.push(h),
                None => {
                    return Err(invalid(format!(
                        "Unknown host {name}; expected claude, codex, cursor, omp or all"
                    )));
                }
            },
        }
    }
    if hosts.is_empty() {
        return Err(StoreError::invalid(
            "Name the hosts: claude, codex, cursor, omp or all",
        ));
    }
    hosts.sort_by_key(|h| HOSTS.iter().position(|x| x == h));
    hosts.dedup();
    let executable = if install {
        let path = match executable {
            Some(p) => PathBuf::from(p),
            None => std::env::current_exe()?,
        };
        if !path.is_absolute() {
            return Err(invalid(format!(
                "{} is not an absolute path",
                path.display()
            )));
        }
        let text = path
            .to_str()
            .ok_or_else(|| StoreError::invalid("the harness path must be valid UTF-8"))?;
        if text.contains(['\n', '\0']) {
            return Err(StoreError::invalid("the harness path must be on one line"));
        }
        Some(text.to_owned())
    } else {
        None
    };
    // Check every host before the first write, so a refused file leaves all hosts unchanged.
    let plans = hosts
        .into_iter()
        .map(|h| plan(h, home, executable.as_deref()))
        .collect::<StoreResult<Vec<Plan>>>()?;
    let mut report = Vec::new();
    for plan in &plans {
        let mut entry = vec![
            ("host".into(), Node::str(plan.host)),
            ("path".into(), Node::str(plan.path.to_string_lossy())),
            ("status".into(), Node::str(plan.status)),
            ("changed".into(), Node::Bool(plan.changed())),
        ];
        if !dry_run
            && plan.changed()
            && let Some(saved) = apply(plan, home)?
        {
            entry.push(("backup".into(), Node::str(saved.to_string_lossy())));
        }
        if install && plan.host == "codex" && plan.changed() {
            entry.push((
                "note".into(),
                Node::str("Review the new hooks in Codex with /hooks before they run."),
            ));
        }
        report.push(Node::Object(entry));
    }
    Ok(Node::Object(vec![
        ("dry_run".into(), Node::Bool(dry_run)),
        ("hosts".into(), Node::Array(report)),
    ]))
}

#[cfg(test)]
mod tests {
    use super::*;

    const EXE: &str = "/opt/task mem/bin/taskmem-harness";

    #[test]
    fn ownership_needs_the_harness_and_the_host() {
        assert!(owned_command("taskmem-harness claude", "claude"));
        assert!(owned_command(
            "'/opt/task mem/bin/taskmem-harness' claude",
            "claude"
        ));
        assert!(owned_command("\"/x/taskmem-harness\" codex", "codex"));
        assert!(!owned_command("taskmem-harness claude", "codex"));
        assert!(!owned_command("taskmem-harness claude --x", "claude"));
        assert!(!owned_command("my-taskmem-harness claude", "claude"));
        assert!(!owned_command("'taskmem-harness claude", "claude"));
        assert_eq!(shell_quote("/a/b-c_d.e"), "/a/b-c_d.e");
        assert_eq!(shell_quote("/a b/it's"), "'/a b/it'\\''s'");
        assert_eq!(
            shell_words(&shell_quote("/a b/it's")).unwrap(),
            vec!["/a b/it's".to_owned()]
        );
    }

    fn settings(text: &str) -> Node {
        Node::parse(text.as_bytes()).unwrap()
    }

    #[test]
    fn windows_commands_round_trip_through_settings() {
        for command in [
            r"'C:\Program Files\TaskMem\taskmem-harness.exe' claude",
            r#""C:\Program Files\TaskMem\taskmem-harness.exe" claude"#,
            r"C:\tools\TASKMEM-HARNESS.EXE claude",
            r"'\\?\C:\tools\taskmem-harness.exe' claude",
            r"\\server\share\taskmem-harness.exe claude",
            r"C:/Tools/taskmem-harness.exe claude",
        ] {
            let mut root = settings("{}");
            edit_settings(&mut root, "claude", Some(command));
            let mut persisted = settings(&root.dumps(false));
            assert_eq!(
                status(&persisted, "claude", Some(command)),
                "installed",
                "{command}"
            );
            edit_settings(&mut persisted, "claude", Some(command));
            assert_eq!(root, persisted);
            assert_eq!(status(&persisted, "claude", None), "installed");
            edit_settings(&mut persisted, "claude", None);
            assert_eq!(persisted, settings("{}"));
        }
    }

    #[test]
    fn install_keeps_other_hooks_and_replaces_an_old_path() {
        let mut root = settings(
            r#"{"model":"x","hooks":{"Stop":[{"matcher":"","hooks":[
                {"type":"command","command":"/old/taskmem-harness claude","timeout":5},
                {"type":"command","command":"notify"}]},
                {"hooks":[{"type":"command","command":"taskmem-harness claude"}]}]}}"#,
        );
        let command = format!("{} claude", shell_quote(EXE));
        assert_eq!(status(&root, "claude", Some(&command)), "outdated");
        edit_settings(&mut root, "claude", Some(&command));
        let stop = &root.get("hooks").unwrap().get("Stop").unwrap();
        let Node::Array(groups) = stop else { panic!() };
        assert_eq!(groups.len(), 1, "the emptied bare group is dropped");
        assert_eq!(owned_commands(Some(stop), "claude"), vec![command.clone()]);
        let first = &groups[0].get("hooks").unwrap();
        let Node::Array(hooks) = first else { panic!() };
        assert_eq!(hooks.len(), 2);
        assert_eq!(hooks[0].get("timeout"), Some(&Node::Number(5.into())));
        assert_eq!(status(&root, "claude", Some(&command)), "installed");
        let again = root.clone();
        edit_settings(&mut root, "claude", Some(&command));
        assert_eq!(root, again);
        edit_settings(&mut root, "claude", None);
        assert_eq!(status(&root, "claude", None), "absent");
        assert_eq!(root.get("model"), Some(&Node::str("x")));
        let Some(Node::Array(stop)) = root.get("hooks").and_then(|h| h.get("Stop")) else {
            panic!()
        };
        assert_eq!(stop.len(), 1, "the user's notify hook stays");
    }

    #[test]
    fn cursor_hooks_are_flat() {
        let mut root = settings(r#"{"version":1,"hooks":{"stop":[{"command":"x"}]}}"#);
        let command = "taskmem-harness cursor";
        edit_settings(&mut root, "cursor", Some(command));
        assert_eq!(
            root.dumps(false),
            r#"{"version": 1, "hooks": {"stop": [{"command": "x"}], "beforeSubmitPrompt": [{"command": "taskmem-harness cursor"}], "afterAgentResponse": [{"command": "taskmem-harness cursor"}]}}"#
        );
        edit_settings(&mut root, "cursor", None);
        assert_eq!(
            root.dumps(false),
            r#"{"version": 1, "hooks": {"stop": [{"command": "x"}]}}"#
        );
    }

    #[test]
    fn uninstall_leaves_unrelated_empty_settings_alone() {
        for text in [r#"{"hooks":{}}"#, r#"{"hooks":{"Stop":[]}}"#, r#"{"a":1}"#] {
            let mut root = settings(text);
            let before = root.clone();
            edit_settings(&mut root, "claude", None);
            assert_eq!(root, before, "{text}");
        }
    }

    #[test]
    fn omp_extension_replaces_only_the_harness_path() {
        let text = omp_extension(EXE);
        assert!(text.contains(&format!("const harness = \"{EXE}\";")));
        assert!(!text.contains(".local/share/taskmem/venv"));
        assert!(omp_owned(&text));
        assert!(omp_owned(OMP_TEMPLATE));
        assert!(!omp_owned("export default function () {}\n"));
        assert_eq!(text.lines().count(), OMP_TEMPLATE.lines().count());
    }

    #[test]
    fn indentation_follows_the_file() {
        assert_eq!(indentation("{\n    \"a\": 1\n}"), "    ");
        assert_eq!(indentation("{\n\t\"a\": 1\n}"), "\t");
        assert_eq!(indentation("{}"), "  ");
    }
}
