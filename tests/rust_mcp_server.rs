//! Black-box stdio MCP server tests against the `taskmem` binary using isolated SQLite databases.
use serde_json::{Value, json};
use std::{
    collections::BTreeSet,
    io::{BufRead, BufReader, Write},
    path::Path,
    process::{Child, ChildStdin, Command, Stdio},
    sync::mpsc::{self, Receiver},
    thread,
    time::{Duration, Instant},
};
use tempfile::tempdir;

const VERSION: &str = "2025-11-25";
const BINARY: &str = env!("CARGO_BIN_EXE_taskmem");

fn base_command(program: &str, db: &Path) -> Command {
    let mut cmd = Command::new(program);
    cmd.arg("--db")
        .arg(db)
        .arg("--namespace")
        .arg("synthetic")
        .env_remove("TASKMEM_PROFILE_OWNER")
        .env_remove("TASKMEM_ATTACHED_MAX_BYTES")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());
    cmd
}

fn command(program: &str, db: &Path, extra: &[&str]) -> Command {
    let mut cmd = base_command(program, db);
    cmd.arg("mcp").args(extra);
    cmd
}

struct Client {
    child: Child,
    input: Option<ChildStdin>,
    replies: Receiver<Value>,
    id: u64,
    info: Value,
}

impl Client {
    fn start(program: &str, db: &Path, extra: &[&str]) -> Self {
        Self::launch(command(program, db, extra))
    }

    fn launch(mut command: Command) -> Self {
        let mut child = command.spawn().unwrap();
        let input = child.stdin.take();
        let stdout = child.stdout.take().unwrap();
        let (tx, replies) = mpsc::channel();
        thread::spawn(move || {
            for line in BufReader::new(stdout).lines() {
                let value = serde_json::from_str(&line.unwrap()).expect("one complete MCP frame");
                if tx.send(value).is_err() {
                    break;
                }
            }
        });
        let mut s = Self {
            child,
            input,
            replies,
            id: 0,
            info: Value::Null,
        };
        s.info = s.rpc("initialize", init_params())["result"].clone();
        s.send(json!({"jsonrpc":"2.0","method":"notifications/initialized"}));
        s
    }

    fn send(&mut self, frame: Value) {
        writeln!(self.input.as_mut().unwrap(), "{frame}").unwrap();
    }
    fn recv(&self) -> Value {
        self.replies
            .recv_timeout(Duration::from_secs(15))
            .expect("MCP response within deadline")
    }
    fn rpc(&mut self, method: &str, params: Value) -> Value {
        self.id += 1;
        self.send(json!({"jsonrpc":"2.0","id":self.id,"method":method,"params":params}));
        let reply = self.recv();
        assert_eq!(reply["id"], self.id, "{reply}");
        reply
    }
    fn call(&mut self, name: &str, args: Value) -> Value {
        let reply = self.rpc("tools/call", json!({"name":name,"arguments":args}));
        assert!(reply.get("error").is_none(), "{reply}");
        reply["result"].clone()
    }
    fn close(mut self) {
        self.input.take();
        let end = Instant::now() + Duration::from_secs(6);
        loop {
            if let Some(exit) = self.child.try_wait().unwrap() {
                assert!(exit.success(), "{exit}");
                return;
            }
            assert!(Instant::now() < end, "stdio EOF did not close the server");
            thread::sleep(Duration::from_millis(10));
        }
    }
}
impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn init_params() -> Value {
    json!({"protocolVersion":VERSION,"capabilities":{},"clientInfo":{"name":"synthetic","version":"1"}})
}

fn success(value: Value) -> Value {
    assert_eq!(value["isError"], false, "{value}");
    assert_eq!(value["content"].as_array().unwrap().len(), 1);
    assert_eq!(value["content"][0]["type"], "text");
    let text = value["content"][0]["text"].as_str().unwrap();
    let structured = &value["structuredContent"];
    assert_eq!(serde_json::from_str::<Value>(text).unwrap(), *structured);
    assert_eq!(text, serde_json::to_string(structured).unwrap());
    structured.clone()
}

fn error(value: Value) -> String {
    assert_eq!(value["isError"], true, "{value}");
    assert!(value.get("structuredContent").is_none());
    assert_eq!(value["content"].as_array().unwrap().len(), 1);
    assert_eq!(value["content"][0]["type"], "text");
    value["content"][0]["text"].as_str().unwrap().to_owned()
}

fn assert_inventory(list: &Value, full: bool) {
    let manifest: Value = serde_json::from_str(include_str!("../assets/mcp-catalog.json")).unwrap();
    let schemas = manifest["mcp"]["full"].as_object().unwrap();
    let tools = list["tools"].as_array().unwrap();
    let names: BTreeSet<_> = tools.iter().map(|t| t["name"].as_str().unwrap()).collect();
    let expected: BTreeSet<_> = if full {
        assert_eq!(schemas.len(), 24);
        schemas.keys().map(String::as_str).collect()
    } else {
        [
            "wake", "recall", "note", "fact", "lookup", "verify", "zoom", "stats",
        ]
        .into_iter()
        .collect()
    };
    assert_eq!(tools.len(), expected.len());
    assert_eq!(names, expected);
    for tool in tools {
        let name = tool["name"].as_str().unwrap();
        assert!(!tool["description"].as_str().unwrap().is_empty());
        for key in ["inputSchema", "outputSchema", "annotations"] {
            assert_eq!(tool[key], schemas[name][key], "{name}.{key}");
        }
    }
    assert_eq!(manifest["mcp"]["profile_only"], json!(["profile"]));
}

#[test]
fn initialize_inventory_and_protocol_errors() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("s.db");
    let mut s = Client::start(BINARY, &db, &[]);
    assert!(!db.exists());
    assert_eq!(s.info["protocolVersion"], VERSION);
    assert_eq!(s.info["serverInfo"]["name"], "TaskMem");
    assert_eq!(s.info["capabilities"], json!({"tools":{}}));
    assert_inventory(&s.rpc("tools/list", json!({}))["result"], false);
    assert!(
        s.info["instructions"]
            .as_str()
            .unwrap()
            .contains("--tools full")
    );
    for name in ["missing", "nap", "profile"] {
        assert_eq!(
            s.rpc("tools/call", json!({"name":name,"arguments":{}}))["error"]["code"],
            -32602
        );
    }
    s.close();
    let mut s = Client::start(BINARY, &db, &["--tools", "full"]);
    assert_inventory(&s.rpc("tools/list", json!({}))["result"], true);
    success(s.call("theory_catalog", json!({})));
    assert!(
        !db.exists(),
        "discovery and pure theory should not create a store"
    );
    assert_eq!(s.rpc("not/a/method", json!({}))["error"]["code"], -32601);
    assert_eq!(
        s.rpc("tools/call", json!({"arguments":{}}))["error"]["code"],
        -32601
    );
    writeln!(s.input.as_mut().unwrap(), "{{invalid").unwrap();
    assert_eq!(s.rpc("ping", json!({}))["result"], json!({}));
    for value in [json!(true), json!(0), json!("1"), json!(120001)] {
        assert_eq!(
            s.rpc(
                "tools/call",
                json!({"name":"nap","_meta":{"taskmem.local/timeoutMs":value}})
            )["error"]["code"],
            -32602
        );
    }
    s.close();
}

#[test]
fn tool_results_validation_and_replay() {
    let dir = tempdir().unwrap();
    let mut s = Client::start(BINARY, &dir.path().join("s.db"), &["--tools", "full"]);
    let args =
        json!({"key":"sample","text":"Synthetic value","idempotency_key":"receipt","event_time":1});
    assert_eq!(success(s.call("fact", args.clone()))["seq"], 0);
    assert_eq!(success(s.call("fact", args))["duplicate"], true);
    let lookup = success(s.call("lookup", json!({"keys":["sample","absent"]})));
    assert_eq!(lookup["revision"], 0);
    let verified = success(s.call(
        "verify",
        json!({"claims":[{"key":"sample","equals":"Synthetic value"}],"revision":0}),
    ));
    assert_eq!(verified["answer"], true);
    assert_eq!(
        success(s.call("nap", json!({"limit":"1"})))["pending"],
        false
    );
    for (name, args) in [
        ("note", json!({})),
        ("lookup", json!({"keys":[],"max_reads":true})),
        (
            "verify",
            json!({"claims":[{"key":"x","equals":"y","exists":true}]}),
        ),
        (
            "model_advance",
            json!({"name":"m","expected_version":"0","event":1}),
        ),
        (
            "model_advance_batch",
            json!({"name":"m","expected_version":0,"events":[]}),
        ),
        ("model_read", json!({"name":"m","query":false})),
        ("wake", json!({"thread_id":"synthetic","demand_decay":"0"})),
    ] {
        assert!(error(s.call(name, args)).starts_with(&format!("Error executing tool {name}:")));
    }
    assert_eq!(
        s.rpc("tools/call", json!({"name":"missing"}))["error"]["code"],
        -32602
    );
    let wake = success(s.call("wake", json!({"repository":"example"})));
    assert_eq!(wake["profile"]["repository"], "example");
    assert_eq!(wake["items"][0]["key"], "sample");
    s.close();
}

#[test]
fn evidence_results_omit_text_already_delivered_in_items_or_inputs() {
    let dir = tempdir().unwrap();
    let mut s = Client::start(BINARY, &dir.path().join("s.db"), &[]);
    let body = "quartz ".repeat(675);
    for (name, args) in [
        (
            "fact",
            json!({"key":"sample","text":body,"idempotency_key":"fact-once"}),
        ),
        ("note", json!({"text":body,"idempotency_key":"note-once"})),
    ] {
        let response = s.call(name, args.clone());
        assert!(response["content"][0]["text"].as_str().unwrap().len() < 512);
        let receipt = success(response);
        assert!(receipt["event"].get("text").is_none());
        assert_eq!(receipt["seq"], receipt["event"]["seq"]);
        assert_eq!(receipt["id"], receipt["event"]["id"]);
        assert_eq!(receipt["event"]["kind"], name);
        assert_eq!(receipt["event"]["active"], true);
        let repeated = success(s.call(name, args));
        assert_eq!(repeated["duplicate"], true);
        assert_eq!(repeated["event"], receipt["event"]);
    }
    for (tool, field) in [("wake", "items"), ("recall", "matches")] {
        let response = s.call(tool, json!({"query":"quartz","budget_chars":8000}));
        assert!(response["content"][0]["text"].as_str().unwrap().len() <= 9_200);
        let result = success(response);
        assert!(result.get("text").is_none());
        let items = result[field].as_array().unwrap();
        assert!(items.iter().all(|item| {
            item["seq"].is_i64()
                && item["kind"].is_string()
                && item["excerpt_truncated"].is_boolean()
        }));
        assert!(items.iter().any(|item| item["text"] == body));
        assert!(items.iter().any(|item| item["excerpt_truncated"] == true));
    }
    assert_eq!(
        success(s.call("zoom", json!({"lo":0})))["items"][0]["text"],
        body
    );
    s.close();
}

#[test]
fn note_normalizes_aliases_and_preserves_existing_tags() {
    let dir = tempdir().unwrap();
    let mut s = Client::start(BINARY, &dir.path().join("s.db"), &[]);
    for (alias, canonical) in [
        ("result", "note"),
        ("handoff", "note"),
        ("summary", "note"),
        ("correction", "note"),
        ("finding", "observation"),
        ("discovery", "observation"),
        ("root_cause", "error"),
        ("root-cause", "error"),
        ("bug", "error"),
        ("issue", "error"),
    ] {
        let receipt = success(s.call(
            "note",
            json!({
                "text":"durable evidence","kind":alias,"tags":["manual"],"idempotency_key":alias
            }),
        ));
        assert_eq!(receipt["event"]["kind"], canonical);
        assert_eq!(receipt["event"]["tags"], json!(["manual", alias]));
        let tags = json!(["manual", alias]).to_string();
        let repeat = success(s.call(
            "note",
            json!({
                "text":"durable evidence","kind":alias,"tags":tags,"idempotency_key":alias
            }),
        ));
        assert_eq!(repeat["duplicate"], true);
        assert_eq!(repeat["event"]["tags"], receipt["event"]["tags"]);
    }
    let missing_tags = success(s.call("note", json!({"text":"report","kind":"result"})));
    assert_eq!(missing_tags["event"]["tags"], json!(["result"]));
    let err = error(s.call("note", json!({"text":"unknown","kind":"invalid"})));
    assert!(err.contains("valid kinds"));
    for kind in [
        "note",
        "decision",
        "observation",
        "error",
        "procedure",
        "fact",
    ] {
        assert!(err.contains(kind), "{err}");
    }
    s.close();
}

#[cfg(unix)]
#[test]
fn attached_wake_keeps_query_evidence_and_includes_matches_once() {
    use std::{fs, os::unix::fs::PermissionsExt};
    let dir = tempdir().unwrap();
    let root = dir.path().canonicalize().unwrap();
    assert!(
        Command::new("git")
            .args(["init", "-q"])
            .arg(&root)
            .status()
            .unwrap()
            .success()
    );
    let reader = root.join("lcode");
    fs::write(&reader, "#!/bin/sh\nexec /bin/cat export.jsonl\n").unwrap();
    fs::set_permissions(&reader, fs::Permissions::from_mode(0o755)).unwrap();
    let evidence = "quartz shipment arrived";
    let header = json!({"format":"lcode-messages-v1","thread":"test-thread","workspace":root});
    let message = json!({"id":"first","kind":"assistant_message","text":evidence});
    fs::write(root.join("export.jsonl"), format!("{header}\n{message}\n")).unwrap();
    let db = root.join("memory.db");
    let mut cmd = command(BINARY, &db, &[]);
    let path = std::env::join_paths(
        std::iter::once(root.clone())
            .chain(std::env::split_paths(&std::env::var_os("PATH").unwrap())),
    )
    .unwrap();
    cmd.env("PATH", path);
    let mut s = Client::launch(cmd);
    for i in 0..9 {
        success(s.call(
            "fact",
            json!({"key":format!("quartz.{i}"),"text":"quartz ".repeat(800)}),
        ));
    }
    let conn = rusqlite::Connection::open(&db).unwrap();
    conn.execute(
        "INSERT INTO lcode_threads(namespace_id,thread,workspace)
         SELECT id,'test-thread',? FROM namespaces WHERE name='synthetic'",
        [&root.to_str().unwrap()],
    )
    .unwrap();
    let args = json!({"query":"quartz","thread_id":"test-thread","budget_chars":8000});
    let wake = success(s.call("wake", args.clone()));
    assert!(wake.get("text").is_none());
    assert!(wake.get("matches").is_none());
    let items = wake["items"].as_array().unwrap();
    assert_eq!(items.last().unwrap()["text"], evidence);
    assert_eq!(items.last().unwrap()["thread_id"], "test-thread");
    assert!(items[..items.len() - 1].iter().all(|item| {
        item["kind"] == "fact" && item["text"].as_str().unwrap().chars().count() <= 450
    }));

    fs::remove_file(root.join("export.jsonl")).unwrap();
    for name in ["recall", "wake"] {
        let result = success(s.call(name, args.clone()));
        assert!(result.get("text").is_none());
        assert_eq!(result["retrieval"]["method"], "source_unavailable");
        assert!(result["notice"].as_str().unwrap().contains("unavailable"));
    }
    s.close();
}

#[test]
fn zoom_and_verify_record_passive_recall_feedback() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("s.db");
    let mut s = Client::start(BINARY, &db, &[]);
    success(s.call("note", json!({"text":"alpha signal one"})));
    success(s.call("note", json!({"text":"beta unrelated"})));
    success(s.call("fact", json!({"key":"marker","text":"alpha signal two"})));
    success(s.call("note", json!({"text":"gamma beacon"})));
    let recalled = success(s.call("recall", json!({"query":"alpha signal"})));
    assert_eq!(recalled["retrieval"]["selection"]["backend"], "cold_start");
    let matched: Vec<i64> = recalled["matches"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["seq"].as_i64().unwrap())
        .collect();
    assert!(matched.contains(&0) && matched.contains(&2), "{matched:?}");
    assert!(!matched.contains(&1), "{matched:?}");

    assert!(error(s.call("zoom", json!({"lo":-1}))).starts_with("Error executing tool zoom"));
    let range = success(s.call("zoom", json!({"lo":0,"hi":3})));
    assert_eq!(range["leaf"], false);
    assert!(
        range["items"]
            .as_array()
            .unwrap()
            .iter()
            .all(|item| item["type"] != "source")
    );
    let unrelated = success(s.call("zoom", json!({"lo":1})));
    assert_eq!(unrelated["leaf"], true);
    assert_eq!(
        success(s.call("recall", json!({"query":"alpha signal"})))["retrieval"]["selection"]["backend"],
        "cold_start"
    );

    let zoomed = success(s.call("zoom", json!({"lo":0})));
    assert_eq!(zoomed["leaf"], true);
    assert_eq!(
        zoomed
            .as_object()
            .unwrap()
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>(),
        ["hi", "items", "leaf", "lo"]
            .into_iter()
            .map(str::to_owned)
            .collect()
    );
    let recalled = success(s.call("recall", json!({"query":"alpha signal"})));
    let selection = &recalled["retrieval"]["selection"];
    assert_eq!(selection["backend"], "rust");
    assert_eq!(selection["mode"], "hybrid");
    assert_eq!(selection["observations"], 1);
    success(s.call("zoom", json!({"lo":0})));
    let verified = success(s.call(
        "verify",
        json!({"claims":[{"key":"marker","equals":"alpha signal two"}]}),
    ));
    assert_eq!(verified["answer"], true);
    assert!(verified.get("selection").is_none());
    success(s.call("wake", json!({"query":"gamma beacon"})));
    success(s.call("zoom", json!({"lo":3})));
    s.close();

    let conn = rusqlite::Connection::open(&db).unwrap();
    let mut stmt = conn
        .prepare("SELECT target_seq, COUNT(*) FROM recall_feedback_v1 GROUP BY target_seq ORDER BY target_seq")
        .unwrap();
    let rows: Vec<(i64, i64)> = stmt
        .query_map([], |row| Ok((row.get(0)?, row.get(1)?)))
        .unwrap()
        .map(|row| row.unwrap())
        .collect();
    assert_eq!(rows, vec![(0, 1), (2, 1), (3, 1)]);
}

fn model() -> Value {
    json!({"name":"sample","family":"register","specification":{"family":"full","rho":"1/4","epsilon":"13/32","horizon":8}})
}

#[test]
fn register_promotion_modes_survive_restart() {
    let dir = tempdir().unwrap();
    for mode in ["auto", "off"] {
        let db = dir.path().join(mode);
        let mut s = Client::start(
            BINARY,
            &db,
            &["--tools", "full", "--register-promotion", mode],
        );
        success(s.call("model_create", model()));
        success(s.call(
            "model_advance",
            json!({"name":"sample","expected_version":0,"event":1}),
        ));
        s.close();
        let conn = rusqlite::Connection::open(&db).unwrap();
        let slot: Option<i64> = conn
            .query_row(
                "SELECT slot_index FROM finite_models WHERE name='sample'",
                [],
                |r| r.get(0),
            )
            .unwrap();
        assert_eq!(
            slot.is_some(),
            mode == "auto" && taskmem::platform::locks::arena_supported()
        );
        drop(conn);
        let mut s = Client::start(
            BINARY,
            &db,
            &["--tools", "full", "--register-promotion", "off"],
        );
        assert_eq!(
            success(s.call("model_read", json!({"name":"sample"})))["version"],
            1
        );
        assert_eq!(
            success(s.call(
                "model_advance",
                json!({"name":"sample","expected_version":0,"event":1})
            ))["duplicate"],
            true
        );
        s.close();
    }
}

#[test]
fn queued_and_active_cancellation_overload_and_ping_while_writer_blocked() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("s.db");
    let mut s = Client::start(BINARY, &db, &[]);
    success(s.call("lookup", json!({"keys":["k"]})));
    let conn = rusqlite::Connection::open(&db).unwrap();
    conn.execute_batch("BEGIN IMMEDIATE").unwrap();
    for id in 2..=33 {
        s.send(json!({"jsonrpc":"2.0","id":id,"method":"tools/call","params":{"name":"note","arguments":{"text":format!("synthetic {id}"),"idempotency_key":format!("test-{id}")}}}));
    }
    s.send(json!({"jsonrpc":"2.0","id":34,"method":"ping"}));
    assert_eq!(s.recv()["id"], 34);
    s.send(json!({"jsonrpc":"2.0","id":35,"method":"tools/call","params":{"name":"note","arguments":{"text":"overflow"}}}));
    let full = s.recv();
    assert_eq!(full["id"], 35);
    assert!(error(full["result"].clone()).contains("queue is full"));

    // The first writer has the connection permit, the last is still in the admission queue.
    for id in [2, 33] {
        s.send(json!({"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":id,"reason":"synthetic cancellation"}}));
    }
    s.send(json!({"jsonrpc":"2.0","id":36,"method":"ping"}));
    assert_eq!(s.recv()["id"], 36);
    conn.execute_batch("ROLLBACK").unwrap();
    let mut ids = BTreeSet::new();
    while ids.len() < 30 {
        let r = s.recv();
        let id = r["id"].as_u64().unwrap();
        assert!((3..=32).contains(&id) && ids.insert(id));
        success(r["result"].clone());
    }
    s.send(json!({"jsonrpc":"2.0","id":37,"method":"ping"}));
    assert_eq!(s.recv()["id"], 37);
    s.close();
    let count: i64 = conn
        .query_row("SELECT count(*) FROM events", [], |r| r.get(0))
        .unwrap();
    assert_eq!(count, 30);
    let cancelled: i64 = conn
        .query_row(
            "SELECT count(*) FROM events WHERE text IN ('synthetic 2','synthetic 33','overflow')",
            [],
            |r| r.get(0),
        )
        .unwrap();
    assert_eq!(cancelled, 0);
}

#[test]
fn concurrent_large_replies_keep_their_ids_and_contents() {
    let dir = tempdir().unwrap();
    let mut s = Client::start(BINARY, &dir.path().join("s.db"), &[]);
    for id in 2..=9 {
        s.send(json!({"jsonrpc":"2.0","id":id,"method":"tools/list"}));
    }
    let mut replies = BTreeSet::new();
    for _ in 2..=9 {
        let r = s.recv();
        assert!(replies.insert(r["id"].as_u64().unwrap()));
        assert_inventory(&r["result"], false);
    }
    assert_eq!(replies, (2..=9).collect());
    s.close();
}

#[cfg(unix)]
fn pipe_session(db: &Path) -> (Child, ChildStdin, BufReader<std::process::ChildStdout>) {
    let mut child = command(BINARY, db, &[]).spawn().unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    writeln!(
        stdin,
        "{}",
        json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":init_params()})
    )
    .unwrap();
    let mut line = String::new();
    stdout.read_line(&mut line).unwrap();
    assert_eq!(serde_json::from_str::<Value>(&line).unwrap()["id"], 1);
    writeln!(
        stdin,
        "{}",
        json!({"jsonrpc":"2.0","method":"notifications/initialized"})
    )
    .unwrap();
    (child, stdin, stdout)
}

#[cfg(unix)]
fn wait_for_pipe_exit(child: &mut Child, timeout: Duration) {
    let deadline = Instant::now() + timeout;
    while child.try_wait().unwrap().is_none() {
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("stdout failure held the server open");
        }
        thread::sleep(Duration::from_millis(30));
    }
}

#[cfg(unix)]
#[test]
fn stalled_stdout_closes_the_server() {
    let dir = tempdir().unwrap();
    let (mut child, mut stdin, _stdout) = pipe_session(&dir.path().join("s.db"));
    let start = Instant::now();
    for id in 2..=40 {
        writeln!(
            stdin,
            "{}",
            json!({"jsonrpc":"2.0","id":id,"method":"tools/list"})
        )
        .unwrap();
    }
    wait_for_pipe_exit(&mut child, Duration::from_secs(22));
    assert!(start.elapsed() >= Duration::from_secs(14));
}

#[cfg(unix)]
#[test]
fn paused_reader_receives_complete_frames_and_broken_pipe_closes_session() {
    let dir = tempdir().unwrap();
    let (mut child, mut stdin, stdout) = pipe_session(&dir.path().join("s.db"));
    for id in 2..=17 {
        writeln!(
            stdin,
            "{}",
            json!({"jsonrpc":"2.0","id":id,"method":"tools/list"})
        )
        .unwrap();
    }
    thread::sleep(Duration::from_millis(150));
    let (tx, rx) = mpsc::channel();
    let reader = thread::spawn(move || {
        for line in stdout.lines().take(16) {
            if tx.send(line.unwrap()).is_err() {
                break;
            }
        }
    });
    let mut ids = BTreeSet::new();
    for _ in 2..=17 {
        let line = rx
            .recv_timeout(Duration::from_secs(5))
            .expect("resumed pipe makes progress");
        let reply: Value = serde_json::from_str(&line).unwrap();
        assert!(ids.insert(reply["id"].as_u64().unwrap()));
        assert_inventory(&reply["result"], false);
    }
    assert_eq!(ids, (2..=17).collect());
    reader.join().unwrap(); // Closes the only read end while the server's stdin remains open.
    writeln!(
        stdin,
        "{}",
        json!({"jsonrpc":"2.0","id":18,"method":"tools/list"})
    )
    .unwrap();
    wait_for_pipe_exit(&mut child, Duration::from_secs(5));
}

#[test]
fn expired_write_cannot_commit_after_the_lock_is_released() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("s.db");
    let mut server = Client::start(BINARY, &db, &[]);
    success(server.call("lookup", json!({"keys":["k"]})));
    let lock = rusqlite::Connection::open(&db).unwrap();
    lock.execute_batch("BEGIN IMMEDIATE").unwrap();
    let reply = server.rpc("tools/call",json!({"name":"note","arguments":{"text":"expired"},"_meta":{"taskmem.local/timeoutMs":75}}));
    assert!(error(reply["result"].clone()).contains("deadline exceeded"));
    lock.execute_batch("ROLLBACK").unwrap();
    assert_eq!(
        success(server.call("note", json!({"text":"survived"})))["seq"],
        0
    );
    server.close();
}

#[cfg(target_os = "linux")]
#[test]
fn four_readers_and_one_writer_can_hold_connections() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("s.db");
    // Idle WAL handles prevent promotion to exclusive locking mode. A rollback
    // journal lets this external writer block every reader at the same point.
    let store = taskmem::service::Store::open(taskmem::service::StoreConfig::new(&db, "synthetic"))
        .unwrap();
    store
        .raw_conn()
        .execute_batch("PRAGMA journal_mode=DELETE")
        .unwrap();
    store.close().unwrap();
    let mut server = Client::start(BINARY, &db, &[]);
    success(server.call("lookup", json!({"keys":["k"]})));
    let lock = rusqlite::Connection::open(&db).unwrap();
    lock.execute_batch("BEGIN EXCLUSIVE").unwrap();
    for id in 10..20 {
        let (name, args) = if id % 2 == 0 {
            ("recall", json!({"query":"note"}))
        } else {
            ("note", json!({"text":format!("test {id}")}))
        };
        server.send(json!({"jsonrpc":"2.0","id":id,"method":"tools/call","params":{"name":name,"arguments":args}}));
    }
    // With SQLite locked, every admitted connection stays open long enough to
    // inspect its actual file descriptor and access mode from outside the server.
    let proc = std::path::PathBuf::from(format!("/proc/{}", server.child.id()));
    let end = Instant::now() + Duration::from_secs(5);
    loop {
        let mut readers = 0;
        let mut writers = 0;
        for fd in std::fs::read_dir(proc.join("fd")).unwrap().flatten() {
            if std::fs::read_link(fd.path()).ok().as_ref() != Some(&db) {
                continue;
            }
            let info = std::fs::read_to_string(proc.join("fdinfo").join(fd.file_name())).unwrap();
            let flags = info
                .lines()
                .find_map(|line| line.strip_prefix("flags:"))
                .unwrap()
                .trim();
            match u32::from_str_radix(flags, 8).unwrap() & 3 {
                0 => readers += 1,
                2 => writers += 1,
                mode => panic!("unexpected SQLite descriptor mode {mode}"),
            }
        }
        assert!(
            readers <= 4 && writers <= 1,
            "open readers {readers}, writers {writers}"
        );
        if (readers, writers) == (4, 1) {
            break;
        }
        assert!(
            Instant::now() < end,
            "only observed {readers} readers and {writers} writers"
        );
        thread::sleep(Duration::from_millis(5));
    }
    lock.execute_batch("ROLLBACK").unwrap();
    drop(lock);
    for _ in 10..20 {
        success(server.recv()["result"].clone());
    }
    server.close();
}

/// Pad a ping request with JSON whitespace to exactly `len` bytes before the newline.
fn padded_ping(id: u64, len: usize) -> String {
    let head = format!(r#"{{"jsonrpc":"2.0","id":{id},"method":"ping""#);
    format!("{head}{}}}", " ".repeat(len - head.len() - 1))
}

#[test]
fn max_frame_bytes_accepts_the_cap_and_closes_on_cap_plus_one() {
    let dir = tempdir().unwrap();
    let mut child = command(
        BINARY,
        &dir.path().join("s.db"),
        &["--max-frame-bytes", "4096"],
    )
    .stderr(Stdio::piped())
    .spawn()
    .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let reply = |stdout: &mut BufReader<_>| {
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        serde_json::from_str::<Value>(&line).unwrap()
    };
    let init = json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":init_params()});
    writeln!(stdin, "{init}").unwrap();
    assert_eq!(reply(&mut stdout)["id"], 1);

    let exact = padded_ping(2, 4096);
    assert_eq!(exact.len(), 4096);
    writeln!(stdin, "{exact}").unwrap();
    assert_eq!(reply(&mut stdout)["id"], 2);

    // A complete frame in the same write as the oversized one is still served.
    let batch = format!("{}\n{}\n", padded_ping(3, 64), padded_ping(4, 4097));
    stdin.write_all(batch.as_bytes()).unwrap();
    assert_eq!(reply(&mut stdout)["id"], 3);

    let deadline = Instant::now() + Duration::from_secs(10);
    let exit = loop {
        if let Some(exit) = child.try_wait().unwrap() {
            break exit;
        }
        assert!(
            Instant::now() < deadline,
            "oversized request left the server open"
        );
        thread::sleep(Duration::from_millis(20));
    };
    assert!(!exit.success());
    let mut stderr = String::new();
    std::io::Read::read_to_string(&mut child.stderr.take().unwrap(), &mut stderr).unwrap();
    assert!(
        stderr.contains("MCP request exceeds 4096 bytes"),
        "{stderr}"
    );
    let mut rest = String::new();
    stdout.read_line(&mut rest).unwrap();
    assert!(
        rest.is_empty(),
        "no reply for the oversized request: {rest}"
    );
}

#[test]
fn max_frame_bytes_rejects_zero() {
    let dir = tempdir().unwrap();
    let out = command(
        BINARY,
        &dir.path().join("s.db"),
        &["--max-frame-bytes", "0"],
    )
    .stderr(Stdio::piped())
    .output()
    .unwrap();
    assert!(!out.status.success());
    assert!(!dir.path().join("s.db").exists());
}

#[test]
fn nesting_beyond_rmcp_limit_closes_with_a_diagnostic() {
    let dir = tempdir().unwrap();
    let mut child = command(BINARY, &dir.path().join("s.db"), &[])
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let reply = |stdout: &mut BufReader<_>| {
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        serde_json::from_str::<Value>(&line).unwrap()
    };
    let init = json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":init_params()});
    writeln!(stdin, "{init}").unwrap();
    assert_eq!(reply(&mut stdout)["id"], 1);
    // Request, params, _meta and 124 arrays: 127 levels, the deepest rmcp parses.
    let nested = |id: u64, arrays: usize| {
        format!(
            r#"{{"jsonrpc":"2.0","id":{id},"method":"ping","params":{{"_meta":{{"x":{}{}}}}}}}"#,
            "[".repeat(arrays),
            "]".repeat(arrays)
        )
    };
    writeln!(stdin, "{}", nested(2, 124)).unwrap();
    assert_eq!(reply(&mut stdout)["id"], 2);
    writeln!(stdin, "{}", nested(3, 125)).unwrap();
    let deadline = Instant::now() + Duration::from_secs(10);
    let exit = loop {
        if let Some(exit) = child.try_wait().unwrap() {
            break exit;
        }
        assert!(
            Instant::now() < deadline,
            "deep request left the client waiting"
        );
        thread::sleep(Duration::from_millis(20));
    };
    assert!(!exit.success());
    let mut stderr = String::new();
    std::io::Read::read_to_string(&mut child.stderr.take().unwrap(), &mut stderr).unwrap();
    assert!(
        stderr.contains("MCP request nests deeper than 127 levels"),
        "{stderr}"
    );
}

/// The largest legal `verify`: 128 claims of 64,000 four-byte characters, in escaped JSON
/// (about 98 MB on one line), fits the default 256 MiB request cap.
#[test]
#[ignore = "heavy: sends a ~98 MB request"]
fn largest_legal_verify_fits_the_default_cap() {
    let dir = tempdir().unwrap();
    let mut s = Client::start(BINARY, &dir.path().join("s.db"), &[]);
    let value = "\\ud83d\\ude00".repeat(64_000);
    let claims: Vec<String> = (0..128)
        .map(|i| format!(r#"{{"key":"k{i}","equals":"{value}"}}"#))
        .collect();
    let frame = format!(
        r#"{{"jsonrpc":"2.0","id":99,"method":"tools/call","params":{{"name":"verify","arguments":{{"claims":[{}]}}}}}}"#,
        claims.join(",")
    );
    assert!(frame.len() > 98_000_000, "{}", frame.len());
    writeln!(s.input.as_mut().unwrap(), "{frame}").unwrap();
    let reply = s.recv();
    assert_eq!(reply["id"], 99, "{reply}");
    let result = success(reply["result"].clone());
    assert_eq!(result["answer"], false, "{result}");
    s.close();
}

#[test]
fn no_create_first_operation_is_lazy_and_retryable() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("missing.db");
    let mut command = base_command(BINARY, &db);
    command.args(["--no-create", "mcp"]);
    let mut server = Client::launch(command);
    assert_inventory(&server.rpc("tools/list", json!({}))["result"], false);
    assert!(error(server.call("wake", json!({}))).contains("No TaskMem database at"));
    assert!(std::fs::read_dir(dir.path()).unwrap().next().is_none());
    drop(
        taskmem::service::Store::open(taskmem::service::StoreConfig::new(&db, "synthetic"))
            .unwrap(),
    );
    success(server.call("wake", json!({})));
    server.close();
}

#[test]
fn memory_server_reuses_one_database_for_reads_and_writes() {
    let dir = tempdir().unwrap();
    let mut cmd = command(BINARY, Path::new(":memory:"), &[]);
    cmd.current_dir(dir.path());
    let mut s = Client::launch(cmd);
    success(s.call("note", json!({"text":"pinned evidence", "pin":true})));
    assert_eq!(
        success(s.call("wake", json!({})))["items"][0]["text"],
        "pinned evidence"
    );
    assert_eq!(success(s.call("stats", json!({})))["reads"]["total"], 1);
    s.close();
    assert!(std::fs::read_dir(dir.path()).unwrap().next().is_none());
}

#[test]
fn missing_thread_falls_back_to_local_evidence_only_for_ordinary_reads() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("store.db");
    let mut s = Client::start(BINARY, &db, &["--tools", "full"]);
    success(s.call(
        "note",
        json!({"text":"evidence from this namespace", "pin":true}),
    ));
    // A different binding must never become the implicit target of the fallback.
    let conn = rusqlite::Connection::open(&db).unwrap();
    conn.execute("INSERT INTO lcode_threads(namespace_id,thread,workspace) SELECT id,'another-thread','/unused' FROM namespaces WHERE name='synthetic'", []).unwrap();
    for (name, field) in [("wake", "items"), ("recall", "matches")] {
        let result = success(s.call(name, json!({"thread_id":"unattached","query":"evidence"})));
        assert_eq!(result[field][0]["text"], "evidence from this namespace");
        assert!(
            result["thread_warning"]
                .as_str()
                .unwrap()
                .contains("Omit thread_id")
        );
    }
    for mode in ["messages", "passages", "timeline"] {
        assert!(
            error(s.call(
                "recall",
                json!({"query":"evidence","thread_id":"unattached","mode":mode})
            ))
            .contains("not attached")
        );
    }
    for (name, args) in [
        (
            "task_status",
            json!({"thread_id":"unattached","query":"status"}),
        ),
        (
            "read_task_source",
            json!({"thread_id":"unattached","item_id":"abc"}),
        ),
        (
            "record_task_check",
            json!({"thread_id":"unattached","item_id":"abc","progress":"ready"}),
        ),
    ] {
        assert!(error(s.call(name, args)).contains("not attached"));
    }
    s.close();
}

#[test]
fn reads_complete_with_a_locked_writer_and_stats_timer_and_eof_flush_exact_counts() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("s.db");
    let mut s = Client::start(BINARY, &db, &[]);
    success(s.call("stats", json!({})));
    let conn = rusqlite::Connection::open(&db).unwrap();
    let persisted = || {
        conn.query_row("SELECT coalesce(sum(reads),0) FROM read_counts", [], |r| {
            r.get::<_, u64>(0)
        })
        .unwrap()
    };
    conn.execute_batch("BEGIN IMMEDIATE").unwrap();
    s.send(json!({"jsonrpc":"2.0","id":101,"method":"tools/call",
        "params":{"name":"note","arguments":{"text":"fresh evidence","pin":true}}}));
    success(s.call("wake", json!({"repository":"repo-a"})));
    success(s.call("recall", json!({"query":"absent"})));
    assert_eq!(persisted(), 0);
    conn.execute_batch("ROLLBACK").unwrap();
    let write = s.recv();
    assert_eq!(write["id"], 101);
    success(write["result"].clone());
    let counts = success(s.call("stats", json!({})))["reads"].clone();
    assert_eq!(counts["empty"], 2);
    assert_eq!(counts["by_tool"]["recall"]["total"], 1);
    assert_eq!(persisted(), 2);
    success(s.call("wake", json!({"repository":"repo-b"})));
    let end = Instant::now() + Duration::from_secs(6);
    while persisted() != 3 {
        assert!(
            Instant::now() < end,
            "periodic flush did not persist the read"
        );
        thread::sleep(Duration::from_millis(20));
    }
    success(s.call("recall", json!({"query":"fresh evidence"})));
    s.close();
    assert_eq!(persisted(), 4);
    assert_eq!(
        conn.query_row(
            "SELECT repository FROM read_counts WHERE tool='wake'",
            [],
            |r| r.get::<_, String>(0)
        )
        .unwrap(),
        "repo-b"
    );
    let usage = Command::new(BINARY)
        .arg("--db")
        .arg(&db)
        .arg("usage")
        .output()
        .unwrap();
    assert!(usage.status.success());
    let scopes: Value = serde_json::from_slice(&usage.stdout).unwrap();
    assert_eq!(scopes["namespaces"][0]["reads"]["total"], 4);
    assert_eq!(
        conn.query_row("SELECT sum(hits) FROM read_counts", [], |r| r
            .get::<_, i64>(0))
            .unwrap(),
        2
    );
}

#[test]
fn failed_stats_flush_preserves_the_batch_for_retry() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("s.db");
    let mut s = Client::start(BINARY, &db, &[]);
    success(s.call("lookup", json!({"keys":["absent"]})));
    let conn = rusqlite::Connection::open(&db).unwrap();
    conn.execute_batch("CREATE TRIGGER fail_counts BEFORE INSERT ON read_counts BEGIN SELECT raise(ABORT,'flush failure'); END").unwrap();
    success(s.call("wake", json!({})));
    assert!(error(s.call("stats", json!({}))).contains("flush failure"));
    success(s.call("recall", json!({"query":"missing"})));
    conn.execute_batch("DROP TRIGGER fail_counts").unwrap();
    assert_eq!(success(s.call("stats", json!({})))["reads"]["total"], 2);
    s.close();
}

#[cfg(unix)]
#[test]
fn partial_stdout_frame_releases_the_read_snapshot() {
    use taskmem::service::{Store, StoreConfig};
    let dir = tempdir().unwrap();
    let db = dir.path().join("s.db");
    let mut writer = Store::open(StoreConfig::new(&db, "synthetic")).unwrap();
    writer
        .fact("large", &"evidence ".repeat(7000), None)
        .unwrap();
    let (mut child, mut stdin, mut stdout) = pipe_session(&db);
    writeln!(
        stdin,
        "{}",
        json!({"jsonrpc":"2.0","id":2,"method":"tools/call",
        "params":{"name":"wake","arguments":{"budget_chars":80000}}})
    )
    .unwrap();
    assert!(stdout.fill_buf().unwrap().starts_with(b"{"));
    writer.fact("next", "new revision", None).unwrap();
    writer
        .raw_conn()
        .busy_timeout(Duration::from_millis(500))
        .unwrap();
    let busy: u32 = writer
        .raw_conn()
        .query_row("PRAGMA wal_checkpoint(TRUNCATE)", [], |r| r.get(0))
        .unwrap();
    assert_eq!(
        busy, 0,
        "partially delivered reply kept a read snapshot alive"
    );
    let mut frame = String::new();
    stdout.read_line(&mut frame).unwrap();
    assert_eq!(
        serde_json::from_str::<Value>(&frame).unwrap()["result"]["isError"],
        false
    );
    drop(stdin);
    assert!(child.wait().unwrap().success());
}

#[test]
fn live_usage_and_simultaneous_stats_flush_all_resident_servers() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("store.db");
    let mut first = Client::start(BINARY, &db, &[]);
    let mut second = Client::start(BINARY, &db, &[]);
    success(first.call("wake", json!({})));
    success(second.call("recall", json!({"query":"evidence"})));
    let usage = Command::new(BINARY)
        .arg("--db")
        .arg(&db)
        .arg("usage")
        .output()
        .unwrap();
    assert!(
        usage.status.success(),
        "{}",
        String::from_utf8_lossy(&usage.stderr)
    );
    let report: Value = serde_json::from_slice(&usage.stdout).unwrap();
    assert_eq!(report["namespaces"][0]["reads"]["total"], 2);
    for server in [&mut first, &mut second] {
        success(server.call("wake", json!({})));
    }
    let stats = json!({"jsonrpc":"2.0","id":55,"method":"tools/call","params":{"name":"stats","arguments":{}}});
    first.send(stats.clone());
    second.send(stats);
    for server in [&first, &second] {
        let reply = server.recv();
        assert_eq!(reply["id"], 55);
        assert_eq!(success(reply["result"].clone())["reads"]["total"], 4);
    }
    first.close();
    second.close();
    assert!(std::fs::read_dir(dir.path()).unwrap().all(|entry| {
        !entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".taskmem-reads-")
    }));
}

fn index_status(s: &mut Client) -> String {
    success(s.call("stats", json!({})))["index_status"]
        .as_str()
        .unwrap()
        .to_owned()
}

fn wait_for_fresh(s: &mut Client) {
    let end = Instant::now() + Duration::from_secs(30);
    while index_status(s) != "fresh" {
        assert!(Instant::now() < end, "metric snapshot was not refreshed");
        thread::sleep(Duration::from_millis(200));
    }
}

fn sidecars(db: &Path) -> Vec<String> {
    let mut dir = db.as_os_str().to_owned();
    dir.push(".sidecars");
    std::fs::read_dir(dir).map_or_else(
        |_| vec![],
        |entries| {
            entries
                .map(|e| e.unwrap().file_name().into_string().unwrap())
                .collect()
        },
    )
}

fn notes(s: &mut Client, from: usize, to: usize) {
    for i in from..to {
        success(s.call(
            "note",
            json!({"text":format!("synthetic refresh note {i}")}),
        ));
    }
}

#[test]
fn metric_snapshot_refreshes_in_the_background_and_throttles() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("store.db");
    let mut s = Client::start(BINARY, &db, &[]);
    notes(&mut s, 0, 31);
    // Below the change threshold a new namespace waits; maintenance ticks every two seconds.
    thread::sleep(Duration::from_millis(4500));
    assert_eq!(index_status(&mut s), "absent");
    notes(&mut s, 31, 32);
    wait_for_fresh(&mut s);
    let metric = success(s.call(
        "recall",
        json!({"query":"synthetic refresh","mode":"metric"}),
    ));
    assert_eq!(metric["retrieval"]["index_status"], "fresh");
    // A single write leaves the snapshot stale instead of rebuilding it.
    notes(&mut s, 32, 33);
    thread::sleep(Duration::from_millis(4500));
    assert_eq!(index_status(&mut s), "stale");
    let files = sidecars(&db);
    assert_eq!(files.len(), 1, "{files:?}");
    assert!(files[0].ends_with(".tmidx"));
    s.close();
}

#[test]
fn shutdown_joins_a_background_refresh_and_leaves_a_valid_store() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("store.db");
    let mut cmd = command(BINARY, &db, &[]);
    cmd.stderr(Stdio::piped());
    let mut s = Client::launch(cmd);
    notes(&mut s, 0, 32);
    wait_for_fresh(&mut s);
    // A burst past the threshold makes the next tick rebuild; EOF may arrive first.
    notes(&mut s, 32, 96);
    let mut stderr = s.child.stderr.take().unwrap();
    s.close();
    let mut log = String::new();
    std::io::Read::read_to_string(&mut stderr, &mut log).unwrap();
    assert!(log.is_empty(), "{log}");
    for name in sidecars(&db) {
        assert!(name.ends_with(".tmidx"), "leftover {name}");
    }
    let store = taskmem::service::Store::open(taskmem::service::StoreConfig::new(&db, "synthetic"))
        .unwrap();
    let stats = store.stats().unwrap();
    assert_eq!(stats["source_count"], 96);
    assert_ne!(stats["index_status"], "absent");
    assert_eq!(stats["sidecar_bytes"], stats["index_bytes"], "{stats}");
    let metric = store
        .recall("synthetic refresh", 4, 6000, "metric", false)
        .unwrap();
    assert_eq!(metric["matches"].as_array().unwrap().len(), 4);
}

#[test]
fn resident_servers_share_one_refreshed_snapshot() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("store.db");
    let mut first = Client::start(BINARY, &db, &[]);
    let mut second = Client::start(BINARY, &db, &[]);
    success(second.call("wake", json!({})));
    notes(&mut first, 0, 32);
    success(second.call("wake", json!({})));
    wait_for_fresh(&mut second);
    assert_eq!(index_status(&mut first), "fresh");
    // Both servers may rebuild the same state. Each publish replaces the one snapshot
    // row; a generation left by a busy collection goes at the next publish.
    first.close();
    second.close();
    for name in sidecars(&db) {
        assert!(name.ends_with(".tmidx"), "leftover {name}");
    }
    let store = taskmem::service::Store::open(taskmem::service::StoreConfig::new(&db, "synthetic"))
        .unwrap();
    let stats = store.stats().unwrap();
    assert_eq!(stats["index_status"], "fresh");
    assert_eq!(stats["sidecar_bytes"], stats["index_bytes"], "{stats}");
}

const EVENTS: &str = "io.modelcontextprotocol/events";

fn conflict(value: Value) -> Value {
    assert_eq!(value["isError"], true, "{value}");
    value["structuredContent"].clone()
}

/// Reads frames until `done` accepts one, returning every frame read.
fn frames_until(s: &Client, mut done: impl FnMut(&Value) -> bool) -> Vec<Value> {
    let mut frames = Vec::new();
    loop {
        let frame = s.recv();
        let stop = done(&frame);
        frames.push(frame);
        if stop {
            return frames;
        }
    }
}

#[test]
fn coordination_tools_preconditions_and_leases() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("s.db");
    let mut s = Client::start(BINARY, &db, &["--tools", "coordination"]);
    assert_eq!(
        s.info["capabilities"],
        json!({"tools":{}, "extensions":{EVENTS:{"listChanged":false}}})
    );
    assert!(
        s.info["instructions"]
            .as_str()
            .unwrap()
            .contains("lease_acquire")
    );
    let list = s.rpc("tools/list", json!({}))["result"].clone();
    let manifest: Value = serde_json::from_str(include_str!("../assets/mcp-catalog.json")).unwrap();
    let names: BTreeSet<_> = list["tools"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| t["name"].as_str().unwrap())
        .collect();
    let expected: BTreeSet<_> = [
        "wake",
        "recall",
        "note",
        "fact",
        "lookup",
        "verify",
        "zoom",
        "stats",
        "changes",
        "lease_acquire",
        "lease_renew",
        "lease_release",
        "lease_status",
        "lease_drop",
    ]
    .into_iter()
    .collect();
    assert_eq!(names, expected);
    for tool in list["tools"].as_array().unwrap() {
        let name = tool["name"].as_str().unwrap();
        if name == "fact" {
            let properties = tool["inputSchema"]["properties"].as_object().unwrap();
            for added in ["expected_seq", "expected_revision", "if_absent"] {
                assert!(properties.contains_key(added), "{added}");
            }
        } else if let Some(frozen) = manifest["mcp"]["full"].get(name) {
            assert_eq!(tool["inputSchema"], frozen["inputSchema"], "{name}");
        }
    }

    // Conditional facts: a mismatch is a typed tool error carrying the current version.
    assert_eq!(
        success(s.call("fact", json!({"key":"owner","text":"Synthetic A"})))["seq"],
        0
    );
    // Like expected_version, preconditions accept only JSON integers.
    error(s.call(
        "fact",
        json!({"key":"owner","text":"Synthetic B","expected_seq":"0"}),
    ));
    let stale = conflict(s.call(
        "fact",
        json!({"key":"owner","text":"Synthetic B","expected_seq":5}),
    ));
    assert!(!stale.to_string().is_empty());
    assert_eq!(stale["type"], "fact_precondition_failed");
    assert_eq!(stale["current"]["seq"], 0);
    assert_eq!(stale["current"]["revision"], 0);
    let replaced = success(s.call(
        "fact",
        json!({"key":"owner","text":"Synthetic B","expected_seq":0,"expected_revision":0}),
    ));
    assert_eq!(replaced["seq"], 1);
    let taken = conflict(s.call(
        "fact",
        json!({"key":"owner","text":"Synthetic C","if_absent":true}),
    ));
    assert_eq!(taken["current"]["seq"], 1);
    assert!(
        error(s.call(
            "fact",
            json!({"key":"owner","text":"Synthetic C","if_absent":true,"expected_seq":1})
        ))
        .contains("if_absent cannot be combined")
    );
    assert!(
        error(s.call(
            "note",
            json!({"text":"Synthetic note","kind":"note","if_absent":true})
        ))
        .contains("preconditions apply only to facts")
    );

    // Leases fence stale holders and stay out of the evidence stream.
    let granted = success(s.call(
        "lease_acquire",
        json!({"scope":"task/1","holder":"agent-a","ttl_secs":60,"metadata":{"step":1}}),
    ));
    assert_eq!(granted["acquired"], true);
    assert_eq!(granted["lease"]["epoch"], 1);
    let busy = success(s.call(
        "lease_acquire",
        json!({"scope":"task/1","holder":"agent-b","ttl_secs":60}),
    ));
    assert_eq!(busy["acquired"], false);
    assert_eq!(busy["lease"]["holder"], "agent-a");
    let fenced = conflict(s.call(
        "lease_renew",
        json!({"scope":"task/1","holder":"agent-a","epoch":2,"ttl_secs":60}),
    ));
    assert_eq!(fenced["type"], "lease_fenced");
    assert_eq!(
        success(s.call(
            "lease_renew",
            json!({"scope":"task/1","holder":"agent-a","epoch":1,"ttl_secs":30})
        ))["renewed"],
        true
    );
    let status = success(s.call("lease_status", json!({"holder":"agent-a"})));
    assert_eq!(status["leases"].as_array().unwrap().len(), 1);
    let dropped = success(s.call(
        "lease_drop",
        json!({"holder":"agent-a","handoff":"Synthetic handoff","session":"run-1"}),
    ));
    assert_eq!(dropped["released"], json!([{"scope":"task/1","epoch":1}]));
    assert_eq!(dropped["handoff"]["event"]["kind"], "note");
    assert!(dropped["handoff"]["event"].get("text").is_none());
    let regranted = success(s.call(
        "lease_acquire",
        json!({"scope":"task/1","holder":"agent-b","ttl_secs":60,"metadata":null}),
    ));
    assert_eq!(regranted["lease"]["epoch"], 2);
    assert_eq!(regranted["lease"]["metadata"], Value::Null);

    let changes = success(s.call("changes", json!({"since_seq":0,"pointers_only":true})));
    let seqs: Vec<_> = changes["changes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|c| c["data"]["seq"].as_i64().unwrap())
        .collect();
    assert_eq!(seqs, [1, 2]);
    assert_eq!(changes["next_since_seq"], 2);
    assert_eq!(changes["has_more"], false);
    assert_eq!(changes["changes"][1]["name"], "taskmem.note.admitted");
    s.close();

    // Without coordination the frozen catalog is served, events are absent, and fact
    // preconditions are still enforced.
    let mut s = Client::start(BINARY, &db, &[]);
    assert_eq!(s.info["capabilities"], json!({"tools":{}}));
    assert_eq!(s.rpc("events/list", json!({}))["error"]["code"], -32601);
    assert_eq!(
        s.rpc("tools/call", json!({"name":"lease_status","arguments":{}}))["error"]["code"],
        -32602
    );
    let taken = conflict(s.call(
        "fact",
        json!({"key":"owner","text":"Synthetic D","if_absent":true}),
    ));
    assert_eq!(taken["type"], "fact_precondition_failed");
    s.close();

    let mut s = Client::start(BINARY, &db, &["--tools", "full,coordination"]);
    let list = s.rpc("tools/list", json!({}))["result"].clone();
    assert_eq!(list["tools"].as_array().unwrap().len(), 30);
    s.close();
}

#[test]
fn events_extension_polls_and_streams_admitted_sources() {
    let dir = tempdir().unwrap();
    let mut s = Client::start(
        BINARY,
        &dir.path().join("s.db"),
        &["--tools", "coordination"],
    );
    let listed = s.rpc("events/list", json!({}))["result"].clone();
    assert_eq!(listed["resultType"], "complete");
    let names: Vec<_> = listed["events"]
        .as_array()
        .unwrap()
        .iter()
        .map(|e| e["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["taskmem.fact.admitted", "taskmem.note.admitted"]);

    success(s.call("fact", json!({"key":"build","text":"Synthetic red"})));
    // A null cursor starts from now.
    let now = s.rpc(
        "events/poll",
        json!({"name":"taskmem.fact.admitted","arguments":{},"cursor":null}),
    )["result"]
        .clone();
    assert_eq!(now["events"], json!([]));
    assert_eq!(now["cursor"], "0");
    success(s.call("note", json!({"text":"Synthetic note","kind":"decision"})));
    success(s.call("fact", json!({"key":"build","text":"Synthetic green"})));
    success(s.call("fact", json!({"key":"other","text":"Synthetic other"})));
    let page = s.rpc(
        "events/poll",
        json!({"name":"taskmem.fact.admitted","arguments":{"keys":["build"]},"cursor":"0"}),
    )["result"]
        .clone();
    assert_eq!(page["events"].as_array().unwrap().len(), 1, "{page}");
    let event = &page["events"][0];
    assert_eq!(event["name"], "taskmem.fact.admitted");
    assert_eq!(event["eventId"], "3");
    assert_eq!(
        event["data"],
        json!({"id":3,"seq":2,"kind":"fact","key":"build","active":true})
    );
    assert!(event.get("cursor").is_none() && event["timestamp"].is_string());
    assert_eq!(page["cursor"], "3");
    assert_eq!(
        (page["truncated"].clone(), page["hasMore"].clone()),
        (json!(false), json!(false))
    );
    let notes = s.rpc(
        "events/poll",
        json!({"name":"taskmem.note.admitted","cursor":"-1","maxEvents":1}),
    )["result"]
        .clone();
    assert_eq!(notes["events"][0]["data"]["kind"], "decision");
    assert_eq!(notes["hasMore"], false);
    let ahead = s.rpc(
        "events/poll",
        json!({"name":"taskmem.fact.admitted","cursor":"99"}),
    )["result"]
        .clone();
    assert_eq!(
        (ahead["truncated"].clone(), ahead["cursor"].clone()),
        (json!(true), json!("3"))
    );
    for (params, code) in [
        (json!({"name":"missing.event"}), -32023),
        (
            json!({"name":"taskmem.fact.admitted","maxAgeMs":1000}),
            -32026,
        ),
        (json!({"name":"taskmem.fact.admitted","cursor":"x"}), -32602),
        (
            json!({"name":"taskmem.fact.admitted","arguments":{"kinds":["note"]}}),
            -32602,
        ),
        (
            json!({"name":"taskmem.fact.admitted","arguments":{"keys":[""]},"cursor":null}),
            -32602,
        ),
        (
            json!({"name":"taskmem.fact.admitted","maxEvents":0}),
            -32602,
        ),
    ] {
        assert_eq!(s.rpc("events/poll", params)["error"]["code"], code);
    }
    // Repeated valid note kinds deduplicate before querying changes.
    let dedup = s.rpc(
        "events/poll",
        json!({
            "name": "taskmem.note.admitted",
            "arguments": {"kinds": ["decision", "decision", "decision", "decision", "decision", "decision", "decision", "decision", "decision"]},
            "cursor": "-1"
        }),
    )["result"]
        .clone();
    assert_eq!(dedup["events"].as_array().unwrap().len(), 1, "{dedup}");

    // Push: active, then each admitted fact, then heartbeats until the client cancels.
    let stream = 9_000;
    s.send(
        json!({"jsonrpc":"2.0","id":stream,"method":"events/stream","params":{
        "name":"taskmem.fact.admitted","cursor":"3","heartbeatMs":250}}),
    );
    let active = s.recv();
    assert_eq!(active["method"], "notifications/events/active", "{active}");
    assert_eq!(active["params"]["cursor"], "3");
    assert_eq!(active["params"]["truncated"], false);
    assert_eq!(
        active["params"]["_meta"]["io.modelcontextprotocol/subscriptionId"],
        stream
    );
    s.send(
        json!({"jsonrpc":"2.0","id":1,"method":"tools/call","params":{
        "name":"fact","arguments":{"key":"build","text":"Synthetic blue"}}}),
    );
    let mut event = Value::Null;
    let mut reply = Value::Null;
    frames_until(&s, |frame| {
        if frame["method"] == "notifications/events/event" {
            event = frame["params"].clone();
        } else if frame["id"] == 1 {
            reply = frame.clone();
        }
        !event.is_null() && !reply.is_null()
    });
    assert_eq!(success(reply["result"].clone())["seq"], 4);
    assert_eq!(event["data"]["seq"], 4);
    assert_eq!(event["cursor"], "4");
    assert_eq!(
        event["_meta"]["io.modelcontextprotocol/subscriptionId"],
        stream
    );
    let beat = frames_until(&s, |frame| {
        frame["method"] == "notifications/events/heartbeat"
    });
    assert_eq!(beat.last().unwrap()["params"]["cursor"], "4");
    s.send(
        json!({"jsonrpc":"2.0","method":"notifications/cancelled","params":{"requestId":stream}}),
    );
    s.send(json!({"jsonrpc":"2.0","id":101,"method":"ping","params":{}}));
    frames_until(&s, |frame| frame["id"] == 101);
    // After cancellation the stream stops; at most a final result may still be in flight.
    thread::sleep(Duration::from_millis(800));
    while let Ok(frame) = s.replies.try_recv() {
        assert!(
            frame["id"] == stream || frame["method"] == "notifications/events/heartbeat",
            "{frame}"
        );
    }
    thread::sleep(Duration::from_millis(800));
    assert!(
        s.replies.try_recv().is_err(),
        "the stream kept sending after cancel"
    );
    s.close();
}

#[test]
fn mcp_accepts_ergonomic_aliases_for_fact_note_lookup_and_zoom() {
    let dir = tempdir().unwrap();
    let mut s = Client::start(BINARY, &dir.path().join("aliases.db"), &[]);

    let fact = success(s.call(
        "fact",
        json!({"key":"deploy.sha","value":"abc1234","source":"ci"}),
    ));
    assert_eq!(fact["seq"], 0);

    let note_content = success(s.call("note", json!({"content":"body via content"})));
    assert_eq!(note_content["seq"], 1);
    let note_body = success(s.call("note", json!({"body":"body via body"})));
    assert_eq!(note_body["seq"], 2);
    let note_summary = success(s.call("note", json!({"summary":"body via summary"})));
    assert_eq!(note_summary["seq"], 3);

    let looked = success(s.call("lookup", json!({"key":"deploy.sha"})));
    assert_eq!(looked["answer"]["deploy.sha"], "abc1234");

    let zoomed = success(s.call("zoom", json!({"seq":1})));
    assert_eq!(zoomed["items"][0]["text"], "body via content");

    let id_err = error(s.call("zoom", json!({"id":999})));
    assert!(id_err.contains("0-based namespace sequence lo"), "{id_err}");

    s.close();
}

#[test]
fn default_wake_stays_within_inline_host_budget() {
    let dir = tempdir().unwrap();
    let mut s = Client::start(BINARY, &dir.path().join("wake-budget.db"), &[]);
    for i in 0..24 {
        let body = format!(
            "Synthetic decision {i}: {}",
            "durable architecture evidence ".repeat(18)
        );
        success(s.call(
            "note",
            json!({"text": body, "kind": "decision", "source": format!("src/{i}")}),
        ));
    }
    let response = s.call("wake", json!({"query": "durable architecture evidence"}));
    let content_len = response["content"][0]["text"].as_str().unwrap().len();
    assert!(
        content_len < 8_000,
        "default wake content length {content_len} risks inline host spill"
    );
    let wake = success(response);
    assert_eq!(wake["budget_chars"], 6000);
    s.close();
}
