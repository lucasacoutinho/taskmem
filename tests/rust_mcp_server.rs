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

fn command(program: &str, db: &Path, extra: &[&str]) -> Command {
    let mut cmd = Command::new(program);
    cmd.arg("--db")
        .arg(db)
        .arg("--namespace")
        .arg("synthetic")
        .arg("mcp")
        .args(extra)
        .env_remove("TASKMEM_PROFILE_OWNER")
        .env_remove("TASKMEM_ATTACHED_MAX_BYTES")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit());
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
        let mut child = command(program, db, extra).spawn().unwrap();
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
    let text: Value = serde_json::from_str(value["content"][0]["text"].as_str().unwrap()).unwrap();
    assert_eq!(text, value["structuredContent"]);
    text
}

fn error(value: Value) -> String {
    assert_eq!(value["isError"], true, "{value}");
    assert!(value.get("structuredContent").is_none());
    assert_eq!(value["content"].as_array().unwrap().len(), 1);
    assert_eq!(value["content"][0]["type"], "text");
    value["content"][0]["text"].as_str().unwrap().to_owned()
}

fn assert_inventory(list: &Value) {
    let manifest: Value = serde_json::from_str(include_str!("../assets/mcp-catalog.json")).unwrap();
    let schemas = manifest["mcp"]["full"].as_object().unwrap();
    let tools = list["tools"].as_array().unwrap();
    let names: BTreeSet<_> = tools.iter().map(|t| t["name"].as_str().unwrap()).collect();
    assert_eq!(tools.len(), schemas.len());
    assert_eq!(names, schemas.keys().map(String::as_str).collect());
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
    assert_inventory(&s.rpc("tools/list", json!({}))["result"]);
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
    let mut s = Client::start(BINARY, &dir.path().join("s.db"), &[]);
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
    assert_eq!(error(s.call("missing", json!({}))), "Unknown tool: missing");
    let wake = success(s.call("wake", json!({"repository":"example"})));
    assert_eq!(wake["profile"]["repository"], "example");
    assert_eq!(wake["items"][0]["key"], "sample");
    s.close();
}

fn model() -> Value {
    json!({"name":"sample","family":"register","specification":{"family":"full","rho":"1/4","epsilon":"13/32","horizon":8}})
}

#[test]
fn register_promotion_modes_survive_restart() {
    let dir = tempdir().unwrap();
    for mode in ["auto", "off"] {
        let db = dir.path().join(mode);
        let mut s = Client::start(BINARY, &db, &["--register-promotion", mode]);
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
        let mut s = Client::start(BINARY, &db, &["--register-promotion", "off"]);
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
    success(s.call("nap", json!({})));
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
        assert_inventory(&r["result"]);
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
        assert_inventory(&reply["result"]);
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
    success(server.call("nap", json!({})));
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
    let mut server = Client::start(BINARY, &db, &[]);
    success(server.call("nap", json!({})));
    let lock = rusqlite::Connection::open(&db).unwrap();
    lock.execute_batch("PRAGMA locking_mode=EXCLUSIVE; BEGIN EXCLUSIVE")
        .unwrap();
    for id in 10..20 {
        let (name, args) = if id % 2 == 0 {
            ("nap", json!({}))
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
