//! Black-box tests of the `taskmem-harness` binary using isolated synthetic Git checkouts
//! and temporary HOME directories.
#![cfg(unix)]

use serde_json::{Value, json};
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};
use taskmem::harness::hooks::{Paths, Process, hook_with_terminal, interactive_host, namespace};

const HARNESS: &str = env!("CARGO_BIN_EXE_taskmem-harness");

/// A fake `lcode` serving `threads.json` and `<thread>.jsonl` from its directory.
const LCODE: &str = r#"#!/bin/sh
dir=$(dirname "$0")
echo "$*" >> "$dir/calls"
case "$1" in
  threads) cat "$dir/threads.json" ;;
  read) cat "$dir/$2.jsonl" ;;
  *) exit 2 ;;
esac
"#;

#[derive(Debug, PartialEq, Eq)]
struct Out {
    code: i32,
    stdout: String,
    stderr: String,
}

struct World {
    _tmp: tempfile::TempDir,
    base: PathBuf,
    bin: PathBuf,
    repo: PathBuf,
    outside: PathBuf,
}

fn git_init(path: &Path) {
    fs::create_dir_all(path).unwrap();
    let ok = Command::new("git")
        .args(["init", "-q"])
        .arg(path)
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .status()
        .unwrap()
        .success();
    assert!(ok, "git init");
}

fn write_executable(path: &Path, text: &[u8]) {
    fs::write(path, text).unwrap();
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    // Another test's fork may briefly hold the new file open for writing (ETXTBSY).
    let start = Instant::now();
    while Command::new(path)
        .arg("--probe-only")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_err()
    {
        assert!(start.elapsed() < Duration::from_secs(10), "never runnable");
        std::thread::sleep(Duration::from_millis(20));
    }
}

impl World {
    fn new() -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let base = tmp.path().canonicalize().unwrap();
        let bin = base.join("bin");
        fs::create_dir_all(&bin).unwrap();
        write_executable(&bin.join("lcode"), LCODE.as_bytes());
        let repo = base.join("repo");
        git_init(&repo);
        let outside = base.join("outside");
        fs::create_dir_all(&outside).unwrap();
        fs::create_dir_all(base.join("home")).unwrap();
        Self {
            _tmp: tmp,
            base,
            bin,
            repo,
            outside,
        }
    }

    fn home(&self) -> PathBuf {
        self.base.join("home")
    }

    fn env(&self, command: &mut Command) {
        command
            .env_clear()
            .env(
                "PATH",
                format!("{}:/usr/local/bin:/usr/bin:/bin", self.bin.display()),
            )
            .env("HOME", self.home())
            .env("TASKMEM_ALLOW_TMP", "1")
            .env("SHELL", "/bin/sh")
            .env("LANG", "C.UTF-8");
        // Preserve TMPDIR so child processes agree with `tempfile::tempdir()` on `temp_dir()`,
        // including on macOS CI where `TMPDIR` points at a physical runner temp directory.
        if let Some(tmpdir) = std::env::var_os("TMPDIR") {
            command.env("TMPDIR", tmpdir);
        }
    }

    fn run(&self, args: &[&str], cwd: &Path, input: Option<&[u8]>) -> Out {
        let mut command = Command::new(HARNESS);
        command.args(args).current_dir(cwd);
        self.env(&mut command);
        command
            .stdin(if input.is_some() {
                Stdio::piped()
            } else {
                Stdio::null()
            })
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = command.spawn().unwrap();
        if let Some(bytes) = input {
            use std::io::Write;
            let mut stdin = child.stdin.take().unwrap();
            let _ = stdin.write_all(bytes);
        }
        let out = child.wait_with_output().unwrap();
        self.normalize(out.status.code().unwrap_or(-1), &out.stdout, &out.stderr)
    }

    fn normalize(&self, code: i32, stdout: &[u8], stderr: &[u8]) -> Out {
        let home = self.home().display().to_string();
        let clean = |b: &[u8]| mask_times(&String::from_utf8_lossy(b).replace(&home, "$HOME"));
        Out {
            code,
            stdout: clean(stdout),
            stderr: clean(stderr),
        }
    }

    /// Exercise hook dispatch against the fixture's ancestor chain regardless of the runner's host.
    fn interactive(&self, program: &str, flags: &str, host: &str, input: &[u8]) -> Out {
        let paths = Paths::with_database(self.home(), self.home().join(".taskmem/memory.sqlite3"));
        let result = hook_with_terminal(host, input, &paths, |name| {
            interactive_host(
                name,
                [
                    Some(Process {
                        args: std::iter::once(program)
                            .chain(flags.split_whitespace())
                            .map(str::to_string)
                            .collect(),
                        tty: 1,
                    }),
                    Some(Process {
                        args: vec!["/bin/sh".into()],
                        tty: 1,
                    }),
                ],
            )
        });
        self.normalize(0, result.stdout.as_bytes(), result.stderr.as_bytes())
    }

    /// The stored notes, oldest first, without timestamps or vectors.
    fn notes(&self) -> Vec<Value> {
        let db = self.home().join(".taskmem").join("memory.sqlite3");
        if !db.exists() {
            return Vec::new();
        }
        let conn = rusqlite::Connection::open(db).unwrap();
        let mut stmt = conn
            .prepare(
                "SELECT n.name, e.seq, e.kind, e.text, e.source, e.tags, e.idempotency_key
                 FROM events e JOIN namespaces n ON n.id = e.namespace_id ORDER BY e.id",
            )
            .unwrap();
        stmt.query_map([], |r| {
            Ok(json!([
                r.get::<_, String>(0)?,
                r.get::<_, i64>(1)?,
                r.get::<_, String>(2)?,
                r.get::<_, String>(3)?,
                r.get::<_, Option<String>>(4)?,
                r.get::<_, String>(5)?,
                r.get::<_, Option<String>>(6)?,
            ]))
        })
        .unwrap()
        .collect::<Result<_, _>>()
        .unwrap()
    }

    fn write_home(&self, relative: &str, text: &str) {
        let path = self.home().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
}

/// Replace the wall-clock times that `usage` prints.
fn mask_times(text: &str) -> String {
    let mut out = String::new();
    for line in text.split_inclusive('\n') {
        match line.split_once("_at\": ") {
            Some((key, rest)) if rest.starts_with(|c: char| c.is_ascii_digit()) => {
                let end = rest.find([',', '\n']).unwrap_or(rest.len());
                out.push_str(&format!("{key}_at\": TIME{}", &rest[end..]));
            }
            _ => out.push_str(line),
        }
    }
    out
}

/// Report a skipped test on the real stderr, which libtest does not capture.
fn skip(why: &str) -> bool {
    use std::io::Write;
    let _ = writeln!(std::io::stderr(), "SKIPPED: {why}");
    false
}

/// Whether this Linux system can run a host detached on a pseudo-terminal.
fn detached_terminal() -> bool {
    let found = |tool: &str| {
        Command::new("sh")
            .args(["-c", &format!("command -v {tool}")])
            .stdout(Stdio::null())
            .status()
            .is_ok_and(|s| s.success())
    };
    if cfg!(target_os = "linux") && found("script") && found("setsid") {
        true
    } else {
        skip("detached terminal tests need Linux, script and setsid")
    }
}

fn prompt(world: &World, session: &str, turn: &str, text: &str) -> Value {
    json!({"hook_event_name": "UserPromptSubmit", "session_id": session, "turn_id": turn,
        "prompt_id": turn, "cwd": world.repo, "prompt": text, "source": "interactive"})
}

fn reply(n: usize, tail: &str) -> String {
    let mut text = String::from("Synthetic final reply. ");
    while text.chars().count() < n {
        text.push_str("The fixture repeats this sentence ünïcode. ");
    }
    let keep: String = text
        .chars()
        .take(n.saturating_sub(tail.chars().count()))
        .collect();
    format!("{keep}{tail}")
}

#[test]
fn temporary_checkout_writes_only_to_an_explicitly_selected_store() {
    let w = World::new();
    let event = json!({"hook_event_name":"Stop", "cwd":w.repo, "session_id":"s", "turn_id":"t",
        "source":"interactive", "last_assistant_message":reply(350, "result")});
    let input = w.base.join("event.json");
    fs::write(&input, event.to_string()).unwrap();
    let invoke = |args: &[&str], db: Option<&str>, allow: Option<&str>| {
        let mut cmd = Command::new(HARNESS);
        w.env(&mut cmd);
        cmd.env_remove("TASKMEM_ALLOW_TMP");
        if let Some(db) = db {
            cmd.env("TASKMEM_DB", db);
        }
        if let Some(allow) = allow {
            cmd.env("TASKMEM_ALLOW_TMP", allow);
        }
        cmd.args(args)
            .current_dir(&w.repo)
            .stdin(fs::File::open(&input).unwrap())
            .output()
            .unwrap()
    };
    let default = w.home().join(".taskmem/memory.sqlite3");
    for allow in [None, Some("0")] {
        assert!(invoke(&["lcode"], None, allow).status.success());
        for verb in ["mcp", "profile", "lcode-replies"] {
            let result = invoke(&[verb], None, allow);
            assert!(!result.status.success(), "{verb}");
            assert!(String::from_utf8_lossy(&result.stderr).contains("TASKMEM_DB"));
        }
        assert!(!default.exists());
    }
    fs::write(
        &input,
        prompt(&w, "s", "p", "You may push in this repository.").to_string(),
    )
    .unwrap();
    assert!(invoke(&["lcode"], None, None).status.success());
    assert!(!default.exists());
    fs::write(&input, event.to_string()).unwrap();
    assert!(invoke(&["lcode"], Some(":memory:"), None).status.success());
    assert!(!w.repo.join(":memory:").exists());
    assert!(
        invoke(&["lcode"], Some("custom.sqlite"), None)
            .status
            .success()
    );
    assert!(!default.exists());
    let count = |db| {
        rusqlite::Connection::open_with_flags(db, rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY)
            .unwrap()
            .query_row("SELECT COUNT(*) FROM events", [], |row| {
                row.get::<_, i64>(0)
            })
            .unwrap()
    };
    assert_eq!(count(w.repo.join("custom.sqlite")), 1);
    assert!(invoke(&["lcode"], None, Some("1")).status.success());
    assert_eq!(count(default.clone()), 1);

    let mut second = event;
    second["turn_id"] = json!("another");
    fs::write(&input, second.to_string()).unwrap();
    // An already initialized home database must also remain untouched.
    assert!(invoke(&["lcode"], None, None).status.success());
    assert_eq!(count(default), 1);
}

#[test]
fn prompt_events_record_scoped_profiles() {
    let w = World::new();
    let feed =
        |host: &str, event: &Value| w.run(&[host], &w.repo, Some(event.to_string().as_bytes()));
    for host in ["lcode", "omp"] {
        let accepted = feed(
            host,
            &prompt(&w, "s1", "t1", "You may push in this repository."),
        );
        assert_eq!(accepted.code, 0, "{accepted:?}");
        if host == "lcode" {
            assert!(accepted.stdout.starts_with("TaskMem saved"), "{accepted:?}");
        }
        assert_eq!(
            feed(
                host,
                &prompt(&w, "s1", "t1", "You may push in this repository.")
            )
            .stdout,
            "\n"
        );
        feed(
            host,
            &prompt(&w, "s1", "t2", "Never commit in this repository."),
        );
        feed(
            host,
            &prompt(
                &w,
                "s2",
                "t1",
                "Always run the synthetic check before review.",
            ),
        );
        feed(host, &prompt(&w, "s2", "t2", "Hello there."));
        feed(host, &prompt(&w, "s3", "t1", "Use terse commit messages."));
        feed(host, &prompt(&w, "s3", "t2", "In this repository."));
        let mut subagent = prompt(&w, "s4", "t1", "You may commit in this repository.");
        subagent["agent_id"] = json!("a1");
        assert_eq!(feed(host, &subagent).stdout, "\n");
        let mut wrong = prompt(&w, "s4", "t2", "You may commit in this repository.");
        wrong["hook_event_name"] = json!("PreToolUse");
        assert_eq!(feed(host, &wrong).code, 0);
        let mut outside = prompt(&w, "s4", "t3", "You may commit in this repository.");
        outside["cwd"] = json!(w.outside);
        assert_eq!(feed(host, &outside).code, 0);
        assert_eq!(
            feed(
                host,
                &prompt(&w, "s4", " ", "You may commit in this repository."),
            )
            .code,
            0
        );
        assert_eq!(
            feed(
                host,
                &json!({"hook_event_name": "UserPromptSubmit", "prompt": 3}),
            )
            .code,
            0
        );
    }
    let mut delegated = prompt(&w, "s5", "t1", "You may commit in this repository.");
    delegated["source"] = json!("rpc");
    assert_eq!(feed("omp", &delegated).stdout, "\n");
    for host in ["claude", "codex", "cursor", "unknown-host"] {
        let mut event = prompt(&w, "s6", "t1", "You may commit in this repository.");
        if host == "cursor" {
            event = json!({"hook_event_name": "beforeSubmitPrompt", "conversation_id": "c",
                "generation_id": "g", "workspace_roots": [w.repo], "prompt": "You may commit in this repository."});
        }
        let out = w.interactive("sh", "", host, event.to_string().as_bytes());
        let expected = if host == "cursor" {
            "{\"continue\":true}\n"
        } else {
            ""
        };
        assert_eq!(out.stdout, expected, "{host}");
    }
    for input in [&b"{"[..], b"[1]", b"", b"\xff", b"\"text\""] {
        for host in ["lcode", "claude", "cursor"] {
            assert_eq!(w.run(&[host], &w.repo, Some(input)).code, 0);
        }
    }
    let big = vec![b' '; 1024 * 1024 + 2];
    assert_eq!(w.run(&["lcode"], &w.repo, Some(&big)).stdout, "\n");
    let profile = w.run(&["profile"], &w.repo, None);
    assert_eq!(profile.code, 0, "{profile:?}");
    let parsed: Value = serde_json::from_str(&profile.stdout).unwrap();
    assert_eq!(parsed["push"], "granted");
    assert_eq!(parsed["commit"], "denied");
    assert!(
        w.notes().is_empty(),
        "prompts write the profile journal, not notes"
    );
}

#[test]
fn repository_aliases_map_and_validate() {
    let w = World::new();
    let aliases = json!({w.repo.to_str().unwrap(): "synthetic/project"}).to_string();
    w.write_home(".taskmem/repositories.json", &aliases);
    let out = w.run(
        &["lcode"],
        &w.repo,
        Some(
            prompt(&w, "s", "t", "You may push in synthetic/project.")
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(out.code, 0, "{out:?}");
    assert!(out.stdout.contains("synthetic/project"), "{out:?}");
    let profile = w.run(&["profile"], &w.repo, None);
    assert_eq!(profile.code, 0, "{profile:?}");
    assert!(profile.stdout.contains("synthetic/project"));
    for bad in [r#"{"/a": "X", "/b": "x"}"#, r#"["x"]"#, r#"{"/a": 1}"#] {
        w.write_home(".taskmem/repositories.json", bad);
        let out = w.run(
            &["lcode"],
            &w.repo,
            Some(
                prompt(&w, "s", "t2", "You may commit.")
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(out.stderr, "TaskMem hook unavailable (ValueError)\n");
    }
}

#[test]
fn final_replies_are_saved_deduplicated_and_truncated() {
    let w = World::new();
    let stop = |session: &str, turn: Option<&str>, text: &str| {
        let mut event = json!({"hook_event_name": "Stop", "session_id": session, "cwd": w.repo,
            "last_assistant_message": text, "source": "interactive"});
        if let Some(t) = turn {
            event["turn_id"] = json!(t);
        }
        event.to_string()
    };
    for host in ["omp", "lcode", "pi"] {
        let out = w.run(
            &[host],
            &w.repo,
            Some(stop("s1", Some("t1"), &reply(300, " END")).as_bytes()),
        );
        assert_eq!(
            out,
            Out {
                code: 0,
                stdout: String::new(),
                stderr: String::new()
            }
        );
        w.run(
            &[host],
            &w.repo,
            Some(stop("s1", Some("t1"), &reply(300, " END")).as_bytes()),
        );
        w.run(
            &[host],
            &w.repo,
            Some(stop("s1", Some("t2"), &reply(150, "")).as_bytes()),
        );
        w.run(
            &[host],
            &w.repo,
            Some(stop("s1", None, &format!("  {}  ", reply(250, ""))).as_bytes()),
        );
        w.run(
            &[host],
            &w.repo,
            Some(stop("s1", None, &reply(250, "")).as_bytes()),
        );
        w.run(
            &[host],
            &w.repo,
            Some(stop("s2", Some("t1"), &reply(4500, " LAST")).as_bytes()),
        );
        w.run(
            &[host],
            &w.repo,
            Some(stop("s2", Some("t1"), &reply(4500, " LAST")).as_bytes()),
        );
        let mut active =
            serde_json::from_str::<Value>(&stop("s3", Some("t1"), &reply(300, ""))).unwrap();
        active["stop_hook_active"] = json!(true);
        w.run(&[host], &w.repo, Some(active.to_string().as_bytes()));
        let mut delegated =
            serde_json::from_str::<Value>(&stop("s3", Some("t2"), &reply(300, ""))).unwrap();
        delegated["source"] = json!("sdk");
        w.run(&[host], &w.repo, Some(delegated.to_string().as_bytes()));
        let mut outside =
            serde_json::from_str::<Value>(&stop("s3", Some("t3"), &reply(300, ""))).unwrap();
        outside["cwd"] = json!(w.outside);
        w.run(&[host], &w.repo, Some(outside.to_string().as_bytes()));
    }
    let progress = "Waiting for the remaining 5 seats. ".repeat(8);
    assert!(progress.len() > 200);
    w.run(
        &["lcode"],
        &w.repo,
        Some(stop("s4", Some("pending"), &progress).as_bytes()),
    );
    w.interactive(
        "sh",
        "",
        "claude",
        stop("s9", Some("t"), &reply(300, "")).as_bytes(),
    );
    let cursor = json!({"hook_event_name": "afterAgentResponse", "conversation_id": "c",
        "generation_id": "g", "workspace_roots": [w.repo], "text": reply(300, "")});
    assert_eq!(
        w.interactive("sh", "", "cursor", cursor.to_string().as_bytes())
            .stdout,
        "{\"continue\":true}\n"
    );
    let notes = w.notes();
    assert_eq!(
        notes.len(),
        9,
        "three notes for each of three hosts: {notes:#?}"
    );
    let long = notes
        .iter()
        .find(|n| n[3].as_str().unwrap().contains("[truncated"))
        .unwrap();
    assert!(
        long[3]
            .as_str()
            .unwrap()
            .ends_with(" … [truncated; the reply had 4500 characters]")
    );
    let saved = long[3].as_str().unwrap().split_once('\n').unwrap().1;
    assert_eq!(
        saved.split_once(" … [truncated").unwrap().0.chars().count(),
        800
    );
    assert_eq!(long[0], namespace(&w.repo));
    let aliases = json!({w.repo.to_str().unwrap(): "synthetic/replies"}).to_string();
    w.write_home(".taskmem/repositories.json", &aliases);
    let usage = w.run(&["usage"], &w.outside, None);
    assert_eq!(usage.code, 0, "{usage:?}");
    assert!(
        usage
            .stdout
            .contains("\"repository\": \"synthetic/replies\""),
        "{}",
        usage.stdout
    );
    assert!(
        usage.stdout.contains("\"auto_sources\": 9"),
        "{}",
        usage.stdout
    );
}

#[test]
fn interactive_hosts_capture_prompts_and_replies() {
    let w = World::new();
    let push = |turn: &str| prompt(&w, "s1", turn, "You may push in this repository.").to_string();
    let out = w.interactive("claude", "", "claude", push("t1").as_bytes());
    assert!(
        out.stdout
            .starts_with("{\"hookSpecificOutput\": {\"hookEventName\": \"UserPromptSubmit\""),
        "{out:?}"
    );
    assert_eq!(
        w.interactive("claude", "", "claude", push("t1").as_bytes())
            .stdout,
        ""
    );
    let hello = prompt(&w, "s1", "t2", "Hello there.").to_string();
    let shown = w.interactive("claude", "", "claude", hello.as_bytes());
    assert!(shown.stdout.contains("TaskMem user profile"), "{shown:?}");
    assert_eq!(
        w.interactive("claude", "-p", "claude", push("t3").as_bytes())
            .stdout,
        ""
    );
    assert_eq!(
        w.interactive("codex", "exec", "codex", push("t4").as_bytes())
            .stdout,
        ""
    );
    let commit = prompt(&w, "s2", "t1", "Never commit in this repository.").to_string();
    w.interactive("codex", "", "codex", commit.as_bytes());
    let cursor = json!({"hook_event_name": "beforeSubmitPrompt", "conversation_id": "c",
        "generation_id": "g", "workspace_roots": [w.repo],
        "prompt": "Always run the synthetic check before review."});
    let out = w.interactive("agent", "", "cursor", cursor.to_string().as_bytes());
    assert_eq!(out.stdout, "{\"continue\":true}\n");
    let stop = json!({"hook_event_name": "Stop", "session_id": "s1", "turn_id": "t9",
        "cwd": w.repo, "last_assistant_message": reply(320, "")});
    assert_eq!(
        w.interactive("claude", "", "claude", stop.to_string().as_bytes())
            .stdout,
        ""
    );
    let after = json!({"hook_event_name": "afterAgentResponse", "conversation_id": "c",
        "generation_id": "g2", "workspace_roots": [w.repo], "text": reply(4600, " FINAL")});
    w.interactive("agent", "", "cursor", after.to_string().as_bytes());
    let notes = w.notes();
    assert_eq!(notes.len(), 2, "{notes:#?}");
    let cursor_note = notes[1][3].as_str().unwrap();
    assert!(cursor_note.contains("[truncated; the reply had 4600 characters] … "));
    assert!(cursor_note.ends_with(" FINAL"));
    assert_eq!(
        cursor_note.split_once("] … ").unwrap().1.chars().count(),
        800
    );
    assert_eq!(notes[1][6], "handoff/cursor/c/g2");

    // Once a deliberate note is saved in the repo namespace, standalone Stop hooks skip auto-capture.
    let mut store = taskmem::service::Store::open(taskmem::service::StoreConfig::new(
        w.home().join(".taskmem").join("memory.sqlite3"),
        namespace(&w.repo),
    ))
    .unwrap();
    store
        .note(&taskmem::service::Note {
            text: "Deliberate procedure recorded before turn stop.".into(),
            kind: taskmem::domain::EventKind::Procedure,
            key: None,
            source: Some("manual".into()),
            tags: vec![],
            pin: false,
            event_time: None,
            idempotency_key: Some("manual-stop-dedup".into()),
        })
        .unwrap();
    drop(store);
    let skipped = json!({"hook_event_name": "Stop", "session_id": "s1", "turn_id": "t10",
        "cwd": w.repo, "last_assistant_message": reply(340, " should be skipped")});
    assert_eq!(
        w.interactive("claude", "", "claude", skipped.to_string().as_bytes())
            .stdout,
        ""
    );
    let all_notes = w.notes();
    assert!(
        !all_notes.iter().any(|n| n[6] == "handoff/claude/s1/t10"),
        "expected Stop hook to skip auto-capture after recent deliberate note: {all_notes:#?}"
    );
}

/// The lcode export of a thread whose one finished run ends with a long assistant reply.
fn lcode_thread(w: &World, thread: &str, at: i64, text: &str) -> Value {
    let rows = [
        json!({"format": "lcode-messages-v1", "thread": thread, "workspace": w.repo}),
        json!({"id": format!("{thread}-u"), "run": "r1", "kind": "user_message", "text": "Synthetic question?", "active": false}),
        json!({"id": format!("{thread}-a"), "run": "r1", "kind": "assistant_message", "text": text, "active": false}),
    ];
    let body: Vec<String> = rows.iter().map(Value::to_string).collect();
    fs::write(
        w.bin.join(format!("{thread}.jsonl")),
        body.join("\n") + "\n",
    )
    .unwrap();
    json!({"thread_id": thread, "last_output_at": at, "status": "idle", "workspace": w.repo, "parent": null})
}

#[test]
fn lcode_attachments_and_replies_work() {
    let w = World::new();
    let threads = json!([
        lcode_thread(&w, "thread-a", 1_000, &reply(400, " A")),
        lcode_thread(&w, "thread-b", 2_000, &reply(400, " B")),
        lcode_thread(
            &w,
            "thread-c",
            3_000,
            &"Waiting for the remaining workers. ".repeat(9)
        ),
    ]);
    fs::write(w.bin.join("threads.json"), threads.to_string()).unwrap();
    let attached = w.run(&["attach-lcode", "thread-a"], &w.repo, None);
    assert_eq!(attached.code, 0, "{attached:?}");
    assert!(
        attached
            .stdout
            .starts_with("{\"thread_id\": \"thread-a\", \"repository\": "),
        "{attached:?}"
    );
    assert_eq!(
        w.run(
            &["attach-lcode", "thread-a", "--retrieval", "passages"],
            &w.repo,
            None,
        )
        .code,
        0
    );
    assert_eq!(
        w.run(
            &["attach-lcode", "thread-a", "--retrieval", "words"],
            &w.repo,
            None,
        )
        .code,
        1
    );
    assert_eq!(w.run(&["detach-lcode", "thread-a"], &w.repo, None).code, 0);
    assert_eq!(w.run(&["detach-lcode", "thread-a"], &w.repo, None).code, 0);
    let first = w.run(&["lcode-replies"], &w.repo, None);
    assert_eq!(first.code, 0, "{first:?}");
    assert_eq!(first.stdout, "{\"saved\": 1, \"changed_threads\": 3}\n");
    assert_eq!(
        w.run(
            &["lcode-replies", w.repo.to_str().unwrap()],
            &w.outside,
            None
        )
        .code,
        0
    );
    assert_eq!(w.run(&["lcode-replies", "off"], &w.repo, None).code, 0);
    assert_eq!(w.run(&["lcode-replies", "off"], &w.outside, None).code, 1);
    assert_eq!(
        w.run(
            &["lcode-replies", w.outside.to_str().unwrap()],
            &w.repo,
            None,
        )
        .code,
        1
    );
    let notes = w.notes();
    assert_eq!(notes.len(), 1);
    assert_eq!(notes[0][6], "handoff/lcode/thread-b/thread-b-a");
}

#[test]
fn command_errors_exit_nonzero() {
    let w = World::new();
    for (args, cwd) in [
        (&["usage"][..], &w.repo),
        (&["usage", "x"][..], &w.repo),
        (&[][..], &w.repo),
        (&["claude", "extra"][..], &w.repo),
        (&["Claude"][..], &w.repo),
        (&["profile", "extra"][..], &w.repo),
        (&["profile"][..], &w.outside),
        (&["remember"][..], &w.outside),
        (&["remember"][..], &w.repo),
        (&["attach-lcode", "t"][..], &w.outside),
        (&["detach-lcode", "t"][..], &w.outside),
        (&["attach-lcode", "t", "--mode", "x"][..], &w.repo),
        (&["recall", "q"][..], &w.outside),
        (&["task-status", "t"][..], &w.outside),
        (&["lcode-replies"][..], &w.outside),
        (&["lcode-replies", "a", "b"][..], &w.repo),
    ] {
        let out = w.run(args, cwd, None);
        assert_eq!(out.code, 1, "{args:?}: {out:?}");
        assert!(!out.stderr.is_empty(), "{args:?}");
    }
}

#[test]
fn read_verbs_run_the_cli_in_the_repository_namespace() {
    let w = World::new();
    let dir = w.base.join("install");
    fs::create_dir_all(&dir).unwrap();
    let harness = dir.join("taskmem-harness");
    write_executable(&harness, &fs::read(HARNESS).unwrap());
    write_executable(
        &dir.join("taskmem"),
        b"#!/bin/sh\nfor a in \"$@\"; do printf '[%s]' \"$a\"; done\nexit 7\n",
    );
    let home = w.home();
    for verb in ["recall", "wake", "read-task-source", "task-status"] {
        let mut command = Command::new(&harness);
        command
            .args([verb, "a query", "--limit", "3"])
            .current_dir(&w.repo);
        w.env(&mut command);
        let out = command.output().unwrap();
        assert_eq!(out.status.code(), Some(7), "{verb}");
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            format!(
                "[--db][{}][--namespace][{}][--profile-owner][local-user][{verb}][a query][--limit][3]",
                home.join(".taskmem/memory.sqlite3").display(),
                namespace(&w.repo)
            )
        );
    }
}

/// `remember` asks its scope question on a terminal and prints the accepted result.
#[test]
fn remember_prompts_for_scope_and_saves_preference() {
    if !detached_terminal() {
        return;
    }
    let w = World::new();
    let input = w.base.join("typed");
    fs::write(&input, "I prefer early returns.\nAll my projects.\n").unwrap();
    let mut command = Command::new("script");
    command
        .arg("-qec")
        .arg(format!("'{HARNESS}' remember < /dev/tty"))
        .arg("/dev/null")
        .current_dir(&w.repo)
        .stdin(fs::File::open(&input).unwrap());
    w.env(&mut command);
    let out = command.output().unwrap();
    let mut out = w.normalize(out.status.code().unwrap_or(-1), &out.stdout, &out.stderr);
    out.stdout = out.stdout.replace('\r', "");
    assert_eq!(out.code, 0, "{out:?}");
    assert!(out.stdout.contains("Only in "), "{out:?}");
    assert!(
        out.stdout.contains("\"style\": \"early returns\""),
        "{out:?}"
    );
}

/// Start `taskmem-harness mcp` in `cwd`, send each request in turn and collect the replies.
fn mcp_session(w: &World, cwd: &Path, args: &[&str], requests: &[Value]) -> Vec<Value> {
    mcp_session_env(w, cwd, args, &[], requests)
}

fn mcp_session_env(
    w: &World,
    cwd: &Path,
    args: &[&str],
    extra_env: &[(&str, &str)],
    requests: &[Value],
) -> Vec<Value> {
    use std::io::{BufRead, BufReader, Write};
    let mut command = Command::new(HARNESS);
    command.arg("mcp").args(args).current_dir(cwd);
    w.env(&mut command);
    for &(k, v) in extra_env {
        command.env(k, v);
    }
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let init = json!({"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {
        "protocolVersion": "2025-06-18", "capabilities": {},
        "clientInfo": {"name": "synthetic", "version": "0"}}});
    let mut replies = Vec::new();
    for request in std::iter::once(&init).chain(requests) {
        writeln!(stdin, "{request}").unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        replies.push(serde_json::from_str(&line).unwrap());
    }
    drop(stdin);
    assert!(child.wait().unwrap().success());
    replies
}

fn tool_names(list: &Value) -> Vec<&str> {
    list["result"]["tools"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["name"].as_str().unwrap())
        .collect()
}

#[test]
fn mcp_outside_a_checkout_serves_only_profile() {
    let w = World::new();
    let call = json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
        "params": {"name": "profile", "arguments": {}}});
    let replies = mcp_session(
        &w,
        &w.outside,
        &["--tools", "full"],
        &[
            json!({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}),
            call,
        ],
    );
    let instructions = replies[0]["result"]["instructions"].as_str().unwrap();
    assert!(
        instructions.starts_with("Call profile with the canonical repository ID"),
        "{instructions}"
    );
    assert!(
        !instructions.contains("Memory holds only"),
        "{instructions}"
    );
    assert_eq!(tool_names(&replies[1]), ["profile"]);
    assert_eq!(replies[2]["result"]["isError"], true, "{}", replies[2]);
    assert!(
        replies[2]["result"]["content"][0]["text"]
            .as_str()
            .unwrap()
            .contains("Supply the canonical repository ID"),
        "{}",
        replies[2]
    );
}

#[test]
fn mcp_in_a_checkout_binds_its_repository() {
    let w = World::new();
    let aliases = json!({w.repo.to_str().unwrap(): "synthetic/project"}).to_string();
    w.write_home(".taskmem/repositories.json", &aliases);
    let call = json!({"jsonrpc": "2.0", "id": 2, "method": "tools/call",
        "params": {"name": "wake", "arguments": {}}});
    let replies = mcp_session(
        &w,
        &w.repo,
        &[],
        &[
            json!({"jsonrpc": "2.0", "id": 1, "method": "tools/list"}),
            call,
        ],
    );
    let instructions = replies[0]["result"]["instructions"].as_str().unwrap();
    assert!(
        instructions.starts_with("Call wake at task startup"),
        "{instructions}"
    );
    assert!(
        !instructions.contains("synthetic/project"),
        "{instructions}"
    );
    assert!(instructions.contains("Memory holds only"), "{instructions}");
    let names = tool_names(&replies[1]);
    assert_eq!(names.len(), 8, "{names:?}");
    assert_eq!(replies[2]["result"]["isError"], false, "{}", replies[2]);
    assert_eq!(
        replies[2]["result"]["structuredContent"]["profile"]["repository"], "synthetic/project",
        "{}",
        replies[2]
    );
    let full = mcp_session(
        &w,
        &w.repo,
        &["--tools", "full"],
        &[json!({"jsonrpc":"2.0","id":1,"method":"tools/list"})],
    );
    assert_eq!(tool_names(&full[1]).len(), 24);
    let coord = mcp_session(
        &w,
        &w.repo,
        &["--tools", "core,coordination"],
        &[json!({"jsonrpc":"2.0","id":1,"method":"tools/list"})],
    );
    assert_eq!(tool_names(&coord[1]).len(), 14);
    assert!(
        coord[0]["result"]["capabilities"]["extensions"]["io.modelcontextprotocol/events"]
            .is_object(),
        "{}",
        coord[0]
    );
    let outside_coord = mcp_session(
        &w,
        &w.outside,
        &["--tools", "core,coordination"],
        &[json!({"jsonrpc":"2.0","id":1,"method":"tools/list"})],
    );
    assert_eq!(tool_names(&outside_coord[1]), ["profile"]);
    assert!(
        outside_coord[0]["result"]["capabilities"]
            .get("extensions")
            .is_none(),
        "{}",
        outside_coord[0]
    );

    // Explicit --workspace flag binds to the repo even when cwd is outside any git checkout.
    let by_flag = mcp_session(
        &w,
        &w.outside,
        &["--workspace", w.repo.to_str().unwrap()],
        &[json!({"jsonrpc":"2.0","id":1,"method":"tools/list"})],
    );
    assert_eq!(tool_names(&by_flag[1]).len(), 8);

    // TASKMEM_WORKSPACE env var also binds when cwd is outside any git checkout.
    let by_env = mcp_session_env(
        &w,
        &w.outside,
        &[],
        &[("TASKMEM_WORKSPACE", w.repo.to_str().unwrap())],
        &[json!({"jsonrpc":"2.0","id":1,"method":"tools/list"})],
    );
    assert_eq!(tool_names(&by_env[1]).len(), 8);
}

// ---------------------------------------------------------------------------------------------
// Hook installation

const EXE: &str = "/opt/synthetic tools/bin/taskmem-harness";

fn install(home: &Path, args: &[&str]) -> (i32, Value, String) {
    let mut command = Command::new(HARNESS);
    command
        .args(args)
        .env_clear()
        .env("HOME", home)
        .env("PATH", "/usr/bin:/bin")
        .current_dir(home);
    let out = command.output().unwrap();
    let report = serde_json::from_slice(&out.stdout).unwrap_or(Value::Null);
    (
        out.status.code().unwrap_or(-1),
        report,
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// Every file under `dir` with its content, sorted by path.
fn snapshot(dir: &Path) -> Vec<(PathBuf, Vec<u8>)> {
    let mut files = Vec::new();
    let mut stack = vec![dir.to_owned()];
    while let Some(d) = stack.pop() {
        for entry in fs::read_dir(&d).unwrap() {
            let path = entry.unwrap().path();
            let meta = fs::symlink_metadata(&path).unwrap();
            if meta.is_dir() {
                stack.push(path);
            } else if meta.is_symlink() {
                files.push((
                    path.clone(),
                    fs::read_link(&path)
                        .unwrap()
                        .into_os_string()
                        .into_encoded_bytes(),
                ));
            } else {
                files.push((path.clone(), fs::read(&path).unwrap()));
            }
        }
    }
    files.sort();
    files
}

fn statuses(report: &Value) -> Vec<(String, String, bool)> {
    report["hosts"]
        .as_array()
        .unwrap()
        .iter()
        .map(|h| {
            (
                h["host"].as_str().unwrap().to_owned(),
                h["status"].as_str().unwrap().to_owned(),
                h["changed"].as_bool().unwrap(),
            )
        })
        .collect()
}

#[test]
fn install_creates_each_host_once_and_a_dry_run_writes_nothing() {
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().canonicalize().unwrap();
    let (code, report, err) = install(&home, &["install", "all", "--dry-run", "--command", EXE]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(report["dry_run"], true);
    let planned = statuses(&report);
    assert_eq!(planned.len(), 4);
    assert!(planned.iter().all(|(_, s, c)| s == "absent" && *c));
    assert!(snapshot(&home).is_empty(), "a dry run creates nothing");

    let (code, report, err) = install(&home, &["install", "all", "--command", EXE]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(statuses(&report), planned);
    let claude: Value =
        serde_json::from_slice(&fs::read(home.join(".claude/settings.json")).unwrap()).unwrap();
    let command = format!("'{EXE}' claude");
    assert_eq!(
        claude["hooks"]["UserPromptSubmit"][0]["hooks"][0]["command"],
        command
    );
    assert_eq!(claude["hooks"]["Stop"][0]["hooks"][0]["timeout"], 10);
    let codex: Value =
        serde_json::from_slice(&fs::read(home.join(".codex/hooks.json")).unwrap()).unwrap();
    assert_eq!(
        codex["hooks"]["Stop"][0]["hooks"][0]["command"],
        format!("'{EXE}' codex")
    );
    let cursor: Value =
        serde_json::from_slice(&fs::read(home.join(".cursor/hooks.json")).unwrap()).unwrap();
    assert_eq!(
        cursor,
        json!({"version": 1, "hooks": {
        "beforeSubmitPrompt": [{"command": format!("'{EXE}' cursor")}],
        "afterAgentResponse": [{"command": format!("'{EXE}' cursor")}]}})
    );
    let omp = fs::read_to_string(home.join(".omp/agent/extensions/taskmem.ts")).unwrap();
    assert!(omp.contains(&format!("const harness = \"{EXE}\";")));
    assert!(!omp.contains("venv"));

    let before = snapshot(&home);
    for args in [
        &["install", "all", "--command", EXE][..],
        &["install", "all", "--dry-run", "--command", EXE],
    ] {
        let (code, report, err) = install(&home, args);
        assert_eq!(code, 0, "{err}");
        assert!(
            statuses(&report)
                .iter()
                .all(|(_, s, c)| s == "installed" && !c)
        );
    }
    assert_eq!(
        snapshot(&home),
        before,
        "a repeated install changes nothing"
    );

    let (code, report, _) = install(&home, &["uninstall", "all"]);
    assert_eq!(code, 0);
    assert!(
        statuses(&report)
            .iter()
            .all(|(_, s, c)| s == "installed" && *c)
    );
    assert!(!home.join(".omp/agent/extensions/taskmem.ts").exists());
    for file in [".claude/settings.json", ".codex/hooks.json"] {
        assert_eq!(
            fs::read_to_string(home.join(file)).unwrap(),
            "{}\n",
            "{file}"
        );
    }
    assert_eq!(
        fs::read_to_string(home.join(".cursor/hooks.json")).unwrap(),
        "{\n  \"version\": 1\n}\n"
    );
    let (_, report, _) = install(&home, &["uninstall", "all"]);
    assert!(
        statuses(&report)
            .iter()
            .all(|(_, s, c)| s == "absent" && !c)
    );
}

#[test]
fn install_preserves_user_settings() {
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().canonicalize().unwrap();
    let settings = home.join(".claude/settings.json");
    fs::create_dir_all(settings.parent().unwrap()).unwrap();
    let original = r#"{
    "theme": "dark",
    "permissions": {"deny": ["Bash(rm:*)"], "allow": []},
    "hooks": {
        "Stop": [
            {"matcher": "", "hooks": [
                {"type": "command", "command": "/old/venv/bin/taskmem-harness claude", "timeout": 30},
                {"type": "command", "command": "synthetic-notify --done"}
            ]}
        ],
        "PreToolUse": [{"matcher": "Bash", "hooks": [{"type": "command", "command": "guard"}]}]
    },
    "zeta": 1.50
}"#;
    fs::write(&settings, original).unwrap();
    fs::set_permissions(&settings, fs::Permissions::from_mode(0o640)).unwrap();
    let (code, report, err) = install(&home, &["install", "claude", "--command", EXE]);
    assert_eq!(code, 0, "{err}");
    assert_eq!(
        statuses(&report),
        vec![("claude".into(), "outdated".into(), true)]
    );
    let backup = PathBuf::from(report["hosts"][0]["backup"].as_str().unwrap());
    assert_eq!(fs::read_to_string(&backup).unwrap(), original);
    assert_eq!(
        fs::metadata(&backup).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert_eq!(
        fs::metadata(&settings).unwrap().permissions().mode() & 0o777,
        0o640
    );
    let text = fs::read_to_string(&settings).unwrap();
    assert!(
        text.starts_with("{\n    \"theme\": \"dark\",\n    \"permissions\""),
        "{text}"
    );
    assert!(text.contains("\"zeta\": 1.50"), "numbers keep their text");
    assert!(
        !text.ends_with('\n'),
        "the missing final newline stays missing"
    );
    let parsed: Value = serde_json::from_str(&text).unwrap();
    let stop = &parsed["hooks"]["Stop"][0]["hooks"];
    assert_eq!(
        stop[0],
        json!({"type": "command", "command": format!("'{EXE}' claude"), "timeout": 30})
    );
    assert_eq!(stop[1]["command"], "synthetic-notify --done");
    assert_eq!(
        parsed["hooks"]["PreToolUse"][0]["hooks"][0]["command"],
        "guard"
    );
    assert_eq!(
        parsed["hooks"]["UserPromptSubmit"][0]["hooks"][0]["command"],
        format!("'{EXE}' claude")
    );

    let (code, _, err) = install(&home, &["uninstall", "claude"]);
    assert_eq!(code, 0, "{err}");
    let parsed: Value = serde_json::from_slice(&fs::read(&settings).unwrap()).unwrap();
    assert_eq!(
        parsed["hooks"]["Stop"][0]["hooks"],
        json!([{"type": "command", "command": "synthetic-notify --done"}])
    );
    assert!(parsed["hooks"].get("UserPromptSubmit").is_none());
    assert_eq!(parsed["permissions"]["deny"][0], "Bash(rm:*)");
}

#[test]
fn install_refuses_files_it_cannot_own() {
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().canonicalize().unwrap();
    // A malformed Codex file stops every host before the first write.
    fs::create_dir_all(home.join(".codex")).unwrap();
    fs::write(home.join(".codex/hooks.json"), "{\"hooks\": [}").unwrap();
    let before = snapshot(&home);
    let (code, _, err) = install(&home, &["install", "all", "--command", EXE]);
    assert_eq!(code, 1);
    assert!(err.contains("not valid JSON"), "{err}");
    assert_eq!(snapshot(&home), before);
    fs::write(
        home.join(".codex/hooks.json"),
        "{\"hooks\": {\"Stop\": {}}}",
    )
    .unwrap();
    let (code, _, err) = install(&home, &["install", "codex", "--command", EXE]);
    assert_eq!(code, 1);
    assert!(err.contains("\"hooks.Stop\" is not an array"), "{err}");
    fs::remove_file(home.join(".codex/hooks.json")).unwrap();

    // An unrelated extension of the same name is a conflict for install and uninstall.
    let ext = home.join(".omp/agent/extensions/taskmem.ts");
    fs::create_dir_all(ext.parent().unwrap()).unwrap();
    fs::write(&ext, "export default function () {}\n").unwrap();
    for verb in ["install", "uninstall"] {
        let (code, _, err) = install(&home, &[verb, "omp", "--dry-run"]);
        assert_eq!(code, 1, "{verb}");
        assert!(err.contains("was not installed by TaskMem"), "{err}");
    }
    assert_eq!(
        fs::read_to_string(&ext).unwrap(),
        "export default function () {}\n"
    );
    // The extension copied verbatim from the Python release is replaced.
    fs::write(&ext, taskmem::harness::install::OMP_TEMPLATE).unwrap();
    let (code, report, _) = install(&home, &["install", "omp", "--command", EXE]);
    assert_eq!(code, 0);
    assert_eq!(
        statuses(&report),
        vec![("omp".into(), "outdated".into(), true)]
    );

    // A symbolic link keeps pointing at the file it names, which receives the change.
    let real = home.join("dotfiles/claude.json");
    fs::create_dir_all(real.parent().unwrap()).unwrap();
    fs::write(&real, "{\"theme\": \"light\"}\n").unwrap();
    fs::create_dir_all(home.join(".claude")).unwrap();
    std::os::unix::fs::symlink(&real, home.join(".claude/settings.json")).unwrap();
    let (code, _, err) = install(&home, &["install", "claude", "--command", EXE]);
    assert_eq!(code, 0, "{err}");
    assert!(
        fs::symlink_metadata(home.join(".claude/settings.json"))
            .unwrap()
            .is_symlink()
    );
    let parsed: Value = serde_json::from_slice(&fs::read(&real).unwrap()).unwrap();
    assert_eq!(parsed["theme"], "light");
    assert!(parsed["hooks"]["Stop"].is_array());

    for args in [
        &["install", "claude", "--command", "relative/taskmem-harness"][..],
        &["install"],
        &["install", "vim"],
    ] {
        let (code, _, _) = install(&home, args);
        assert_eq!(code, 1, "{args:?}");
    }
}

#[test]
fn installed_commands_run_the_harness() {
    let tmp = tempfile::tempdir().unwrap();
    let home = tmp.path().canonicalize().unwrap();
    let (code, _, err) = install(&home, &["install", "claude", "cursor"]);
    assert_eq!(code, 0, "{err}");
    let cursor: Value =
        serde_json::from_slice(&fs::read(home.join(".cursor/hooks.json")).unwrap()).unwrap();
    let command = cursor["hooks"]["beforeSubmitPrompt"][0]["command"]
        .as_str()
        .unwrap();
    let out = Command::new("sh")
        .args(["-c", command])
        .env_clear()
        .env("HOME", &home)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "{\"continue\":true}\n"
    );
}

#[test]
fn shell_installer_retries_build_and_registration_independently() {
    let tmp = tempfile::tempdir().unwrap();
    let bin = tmp.path().join("bin");
    fs::create_dir(&bin).unwrap();
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("scripts/install.sh");
    let prefix = tmp.path().join("task mem's prefix");
    let log = tmp.path().join("builds");
    write_executable(
        &bin.join("cargo"),
        br#"#!/bin/sh
case "$1" in
    metadata) exit 0 ;;
    install) echo build >> "$BUILD_LOG" ;;
    *) exit 2 ;;
esac
while [ "$1" != --root ]; do shift; done
mkdir -p "$2/bin"
touch "$2/bin/taskmem" "$2/bin/taskmem-harness"
chmod +x "$2"/bin/*
exit "$BUILD_RC"
"#,
    );
    write_executable(
        &bin.join("codex"),
        br#"#!/bin/sh
case "$2" in get) exit 1 ;; add) exit "$REGISTER_RC" ;; *) exit 2 ;; esac
"#,
    );
    let install = |build_rc, register_rc, namespace: &str| {
        Command::new("sh")
            .arg(&script)
            .current_dir(tmp.path())
            .args([
                "--prefix",
                "~/task mem's prefix",
                "--register-codex",
                "test",
                "--namespace",
                namespace,
            ])
            .env_clear()
            .env("HOME", tmp.path())
            .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
            .env("BUILD_LOG", &log)
            .env("BUILD_RC", build_rc)
            .env("REGISTER_RC", register_rc)
            .output()
            .unwrap()
    };
    assert!(!install("1", "0", "fixture").status.success());
    assert!(!prefix.exists());
    assert!(!install("0", "1", "fixture").status.success());
    assert!(prefix.join("bin/taskmem").is_file());
    assert!(!prefix.join("codex-server-name.txt").exists());
    assert!(!install("0", "0", "different-request").status.success());
    assert!(
        install("1", "0", "fixture").status.success(),
        "retry needs no build"
    );
    assert_eq!(
        fs::read_to_string(prefix.join("codex-server-name.txt")).unwrap(),
        "test\n"
    );
    assert_eq!(fs::read_to_string(&log).unwrap(), "build\nbuild\n");
    assert!(
        !install("0", "0", "fixture").status.success(),
        "existing install is preserved"
    );
}
