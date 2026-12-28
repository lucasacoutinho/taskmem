//! Black-box tests for the `taskmem` CLI binary.
//! Each test runs isolated fresh processes over synthetic records and temporary directories.
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};
use tempfile::TempDir;

#[cfg(unix)]
const ROOT: &str = env!("CARGO_MANIFEST_DIR");
const BIN: &str = env!("CARGO_BIN_EXE_taskmem");
const FUTURE: &str = "2100-01-01T02:00:00+02:00";

struct Harness {
    root: TempDir,
    environment: BTreeMap<String, String>,
}

impl Harness {
    fn new() -> Self {
        let root = tempfile::tempdir().unwrap();
        fs::create_dir(root.path().join("work")).unwrap();
        Self {
            root,
            environment: BTreeMap::new(),
        }
    }

    fn dir(&self) -> PathBuf {
        self.root.path().join("work")
    }

    fn command(&self) -> Command {
        let mut cmd = Command::new(BIN);
        cmd.current_dir(self.dir())
            .env("TASKMEM_DB", "memory.db")
            .env("TASKMEM_NAMESPACE", "synthetic")
            .env("TASKMEM_PROFILE_OWNER", "test-owner")
            .env_remove("TASKMEM_ATTACHED_MAX_BYTES")
            .envs(&self.environment);
        cmd
    }

    fn call(&self, args: &[&str], input: &str) -> Output {
        let mut cmd = self.command();
        cmd.args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd.spawn().unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        child.wait_with_output().unwrap()
    }

    fn expect(&self, args: &[&str], input: &str, code: i32) -> Output {
        let out = self.call(args, input);
        assert_eq!(
            out.status.code(),
            Some(code),
            "taskmem {args:?}: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        out
    }

    fn json(&self, args: &[&str], input: &str) -> Value {
        let out = self.expect(args, input, 0);
        assert!(
            out.stderr.is_empty(),
            "taskmem {args:?} stderr: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        parse(&out)
    }

    fn seed(&self) {
        self.json(
            &[
                "note",
                "Blue synthetic sample.",
                "--event-time",
                FUTURE,
                "--pin",
            ],
            "",
        );
        self.json(&["fact", "color", "blue", "--event-time", FUTURE], "");
    }
}

fn parse(out: &Output) -> Value {
    serde_json::from_slice(&out.stdout).unwrap()
}

fn parse_err(out: &Output) -> Value {
    serde_json::from_slice(&out.stderr).unwrap()
}

#[test]
fn argument_inventory_and_database_free_commands() {
    let h = Harness::new();
    let manifest: Value = serde_json::from_str(include_str!("../assets/mcp-catalog.json")).unwrap();
    let help = h.expect(&["--help"], "", 0);
    assert!(help.stderr.is_empty());
    let top = String::from_utf8(help.stdout).unwrap();
    for command in manifest["commands"].as_object().unwrap().keys() {
        assert!(top.contains(command), "{command}");
        let sub = h.expect(&[command, "--help"], "", 0);
        assert!(!sub.stdout.is_empty() && sub.stderr.is_empty(), "{command}");
    }
    let version = h.expect(&["--version"], "", 0);
    assert_eq!(
        String::from_utf8(version.stdout).unwrap().trim(),
        format!("TaskMem {}", env!("CARGO_PKG_VERSION"))
    );
    let block = h.expect(&["codex-block"], "", 0);
    assert_eq!(block.stdout, include_bytes!("../AGENTS.md"));
    let catalog = h.json(&["theory", "catalog"], "");
    assert_eq!(catalog["families"].as_array().unwrap().len(), 12);
    let realized = h.json(
        &["theory", "temporal", "realize", "--stdin"],
        r#"{"kind":"window","width":3}"#,
    );
    assert_eq!(realized["dimension"], 3);
    assert!(!h.dir().join("memory.db").exists());
}

#[test]
fn json_depth_limit_is_checked_before_theory_evaluation() {
    let h = Harness::new();
    let query = |depth| {
        format!(
            "{{\"kind\":\"sum\",\"extra\":{}0{}}}",
            "[".repeat(depth),
            "]".repeat(depth)
        )
    };
    let args = ["theory", "temporal", "realize", "--stdin"];
    let ok = h.json(&args, &query(255));
    assert_eq!(ok["dimension"], 1);
    let err = h.expect(&args, &query(256), 2);
    assert!(err.stdout.is_empty());
    assert_eq!(
        parse_err(&err),
        json!({"error":"JSON nesting exceeds 256 levels","type":"ValueError"})
    );
}

#[test]
fn nonstandard_json_numbers_are_rejected() {
    let h = Harness::new();
    let err = h.expect(
        &["theory", "six_state", "start", r#"{"unused": NaN}"#],
        "",
        2,
    );
    assert!(err.stdout.is_empty());
    assert_eq!(parse_err(&err)["type"], "JSONDecodeError");
}

#[test]
fn keyed_history_and_source_payloads() {
    let h = Harness::new();
    h.seed();
    fs::write(h.dir().join("input.txt"), "Amber café.\r\nNext line.\r").unwrap();
    let note = h.json(
        &[
            "note",
            "--file",
            "input.txt",
            "--event-time",
            FUTURE,
            "--tag",
            "first",
            "--tag",
            "second",
            "--source",
            "unit:sample",
        ],
        "",
    );
    assert_eq!(note["event"]["seq"], 2);
    assert_eq!(note["event"]["text"], "Amber café.\nNext line.\n");
    let fact = h.json(
        &[
            "fact",
            "color",
            "--stdin",
            "--event-time",
            FUTURE,
            "--idempotency-key",
            "new-color",
        ],
        "green\n",
    );
    assert_eq!(fact["duplicate"], false);
    let receipt = h.json(
        &[
            "fact",
            "color",
            "--file",
            "-",
            "--event-time",
            FUTURE,
            "--idempotency-key",
            "new-color",
        ],
        "green\n",
    );
    assert_eq!(receipt["duplicate"], true);
    assert_eq!(receipt["event"]["id"], fact["event"]["id"]);

    let looked = h.json(
        &["lookup", "color", "absent", "color", "--revision", "1"],
        "",
    );
    assert_eq!(looked["revision"], 1);
    assert_eq!(looked["answer"]["color"], "blue");
    assert_eq!(looked["answer"]["absent"], Value::Null);

    let verified = h.json(
        &["verify", "--stdin", "--max-reads", "0"],
        r#"[{"key":"color","equals":"green\n"}]"#,
    );
    assert_eq!(verified["status"], "unresolved");

    let truncated = h.json(&["read-fact", "color", "--budget-chars", "1"], "");
    assert_eq!(truncated["status"], "abstain");

    let exported = h.json(&["export"], "");
    assert_eq!(exported.as_array().unwrap().len(), 4);
    assert!(h.json(&["usage"], "")["namespaces"].is_array());
    assert_eq!(h.json(&["stats"], "")["source_count"], 4);

    let revised = h.json(&["revise", "#1", "replacement"], "");
    assert_eq!(revised["event"]["text"], "replacement");
    let stale = h.expect(&["lookup", "color", "--revision", "1"], "", 2);
    assert_eq!(parse_err(&stale)["type"], "ValueError");

    let redacted = h.json(&["redact", "#0"], "");
    assert_eq!(redacted["redacted"], true);
    for seq in ["0", "1"] {
        h.expect(
            &[
                "learn-recall",
                "blue",
                "--relevant-seq",
                seq,
                "--observation-id",
                "ineligible",
            ],
            "",
            2,
        );
    }
    let scrubbed = h.json(&["scrub"], "");
    assert_eq!(scrubbed["storage_scrub"]["complete"], true);
    let empty = h.json(&["--namespace", "empty", "lookup", "color"], "");
    assert_eq!(empty["answer"]["color"], Value::Null);
}

#[test]
fn summaries_retrieval_and_index() {
    let h = Harness::new();
    h.seed();
    let task = h.json(&["nap"], "")["tasks"][0].clone();
    let digest = task["expected_digest"].as_str().unwrap();
    let merged = h.json(
        &[
            "merge",
            "0",
            "1",
            "--summary",
            "Two synthetic records.",
            "--expected-digest",
            digest,
        ],
        "",
    );
    assert_eq!(merged["lo"], 0);
    assert_eq!(merged["hi"], 1);
    let zoomed = h.json(&["zoom", "#0", "#1"], "");
    assert_eq!(zoomed["lo"], 0);
    assert_eq!(zoomed["hi"], 1);
    assert_eq!(zoomed["items"].as_array().unwrap().len(), 2);
    h.json(&["forget-summary", "0", "1"], "");
    for mode in [
        "auto", "hybrid", "bm25", "lexical", "metric", "messages", "passages", "timeline",
    ] {
        let recalled = h.json(&["recall", "  blue  ", "--mode", mode], "");
        assert!(recalled["matches"].is_array(), "{mode}");
    }
    h.json(
        &[
            "learn-recall",
            "blue",
            "--relevant-seq",
            "#0",
            "--observation-id",
            "label",
        ],
        "",
    );
    let weighted = h.json(
        &[
            "recall",
            "--stdin",
            "--demand-context",
            "previous_source",
            "--demand-decay",
            "2/3",
        ],
        "blue\n",
    );
    assert_eq!(
        weighted["retrieval"]["selection"]["demand_context"],
        "unconditional_backoff"
    );
    assert!(
        h.json(&["wake", "--query", "blue", "--budget-chars", "1500"], "")["text"]
            .as_str()
            .unwrap()
            .contains("blue")
    );
    let text_recall = h.expect(
        &["recall", "blue", "--text-only", "--budget-chars", "11"],
        "",
        0,
    );
    assert!(
        String::from_utf8(text_recall.stdout)
            .unwrap()
            .chars()
            .count()
            <= 11
    );
    let text_wake = h.expect(&["wake", "--text-only", "--budget-chars", "9"], "", 0);
    assert!(String::from_utf8(text_wake.stdout).unwrap().chars().count() <= 9);
    let idx = h.json(
        &[
            "consolidate",
            "--clusters",
            "2",
            "--seed",
            "42",
            "--epochs",
            "1",
        ],
        "",
    );
    assert_eq!(idx["source_count"], 2);
    let metric = h.json(&["recall", "blue", "--mode", "metric"], "");
    assert_eq!(metric["retrieval"]["index_status"], "fresh");
}

#[test]
fn persistent_model_processes_and_retries() {
    let h = Harness::new();
    h.json(
        &["model-create", "total", "temporal", r#"{"kind":"sum"}"#],
        "",
    );
    h.json(&["model-advance", "total", "#0", "5"], "");
    let batch = ["model-advance-batch", "total", "1", "--stdin"];
    let first = h.json(&batch, r#"[2,"-3/4"]"#);
    assert_eq!(first["duplicate"], false);
    assert_eq!(first["version"], 3);
    assert_eq!(h.json(&batch, r#"[2,"-3/4"]"#)["duplicate"], true);
    let read = h.json(&["model-read", "total"], "");
    assert_eq!(read["answer"]["output"], "25/4");
    let listed = h.json(&["model-list", "--limit", "1", "--after", "a"], "");
    assert_eq!(listed["models"][0]["name"], "total");
    h.expect(&["model-advance", "total", "0", "10"], "", 2);
}

#[test]
fn folded_payload_and_countdown_survive_reopen_and_retry() {
    let h = Harness::new();
    let spec = r#"{"family":"folded","stride":2,"horizon":128,"rho":"1/4","epsilon":"13/32"}"#;
    let created = h.json(&["model-create", "pair", "register", spec], "");
    assert_eq!(created["payload_bits"], 66);
    assert_eq!(created["payload_bytes"], 9);
    let mut events = vec![0; 129];
    events[0] = 1;
    let events = serde_json::to_string(&events).unwrap();
    let batch = ["model-advance-batch", "pair", "0", "--stdin"];
    assert_eq!(h.json(&batch, &events)["version"], 129);
    assert_eq!(h.json(&batch, &events)["duplicate"], true);

    // The oldest sample crosses the first limb boundary. The next zero
    // consumes the countdown, then another zero shifts the sample out.
    let oldest = || h.json(&["model-read", "pair", "128"], "")["answer"]["value"].clone();
    let high = json!({"numerator":19, "denominator":32});
    assert_eq!(oldest(), high);
    h.expect(&["model-advance-batch", "pair", "129", "[0,2]"], "", 2);
    h.json(&["model-advance", "pair", "129", "0"], "");
    assert_eq!(oldest(), high);
    h.json(&["model-advance", "pair", "130", "0"], "");
    assert_eq!(oldest(), json!({"numerator":13, "denominator":32}));
}

#[test]
fn global_defaults_environment_and_initialization() {
    let h = Harness::new();
    h.seed();
    let init = h.json(&["init"], "");
    assert_eq!(init["db"], h.dir().join("memory.db").to_str().unwrap());
    assert_eq!(init["namespace"], "synthetic");

    let out = h
        .command()
        .env_remove("TASKMEM_DB")
        .env_remove("TASKMEM_NAMESPACE")
        .env_remove("TASKMEM_WORKSPACE")
        .env_remove("TASKMEM_ALLOW_TMP")
        .env_remove("TASKMEM_PROFILE_OWNER")
        .env("HOME", h.dir())
        .env("USERPROFILE", h.dir())
        .arg("init")
        .output()
        .unwrap();
    assert!(out.status.success());
    let v = parse(&out);
    assert_eq!(v["namespace"], "default");
    assert_eq!(
        Path::new(v["db"].as_str().unwrap()).canonicalize().unwrap(),
        h.dir()
            .join(".taskmem")
            .join("memory.sqlite3")
            .canonicalize()
            .unwrap()
    );

    h.expect(&["--no-create", "--db", "missing.db", "stats"], "", 1);
    h.expect(&["--no-create", "init"], "", 2);
    h.expect(&["--db", ".", "stats"], "", 1);
    assert!(!h.dir().join("missing.db").exists());
}

#[test]
fn syntax_and_domain_failures_return_expected_exit_codes() {
    let h = Harness::new();
    for args in [
        vec!["note", "--event-time", "nan"],
        vec!["note", "--event-time", "bad", "--file"],
        vec!["note", "text", "--pin=true"],
        vec!["nap", "--limit", "100000000000000000000"],
        vec!["lookup", "--max-reads", "100000000000000000000"],
        vec![
            "learn-recall",
            "q",
            "--limit",
            "129",
            "--relevant-seq",
            "1",
            "--observation-id",
            "invalid",
        ],
        vec!["note", "--event-time", "2020-01-02T03:04:05"],
        vec!["note", "a", "--stdin"],
        vec!["note", "--stdin", "--file", "f"],
        vec!["note", "--file", "f", "--stdin"],
        vec!["note", "v", "--kind", "invalid"],
        vec!["interpret"],
        vec!["model-create", "x", "unsupported", "{}"],
        vec!["zoom", "-1"],
        vec!["zoom", "9999999999999999999999"],
        vec!["lookup", "--revision", "9999999999999999999999"],
        vec![
            "model-advance-batch",
            "m",
            "9999999999999999999999",
            "[1,2]",
        ],
        vec!["consolidate", "--seed", "9999999999999999999999"],
        vec!["lookup", "--revision", "-2"],
        vec!["lookup", "--max-reads"],
        vec!["recall", "q", "--budget-chars", "100001"],
        vec!["model-list", "--limit", "0"],
        vec!["-V"],
        vec!["read-fact", "-K"],
        vec!["note", "--s", "value"],
        vec!["note", "--file", "-1e2"],
        vec!["note", "v", "--event-time", "-inf"],
        vec!["note", "--unknown", "text"],
        vec!["consolidate", "--seed", "bad"],
        vec!["fact", "key", "--source", "test", "late"],
        vec!["theory", "catalog", "--file", "f", "late"],
        vec![
            "lookup",
            "a",
            "--max-reads",
            "1",
            "b",
            "--revision",
            "-1",
            "c",
        ],
        vec!["verify", "not-json"],
        vec!["verify", "\u{feff}{}"],
        vec!["verify", r#"{"quoted":"invalid\x"}"#],
        vec!["verify", "[\n  null true]"],
        vec!["verify", "[1,]"],
        vec!["verify", r#"[{"key":"a","exists":1}]"#],
        vec!["wake", "--repository", "repo", "--text-only"],
        vec!["merge", "0", "1", "a", "--summary", "b"],
        vec![
            "learn-recall",
            "q",
            "--relevant-seq",
            "2",
            "--observation-id",
            "missing",
        ],
        vec!["fact", "", "v"],
    ] {
        let out = h.expect(&args, "", 2);
        assert!(out.stdout.is_empty(), "{args:?}");
        assert!(!out.stderr.is_empty(), "{args:?}");
    }
    h.expect(&["note", "--file", "missing.txt"], "", 1);
    fs::write(h.dir().join("invalid-utf8"), [b'a', 0xff]).unwrap();
    h.expect(&["note", "--file", "invalid-utf8"], "", 2);
    h.json(&["nap", "--limit", "٢"], "");
    for time in [
        "2020-01-01T00:00:00+00:60",
        "١٢٣.٤",
        "1_000.25",
        "1969-12-31T23:59:59.999999Z",
    ] {
        h.json(&["note", "-1", "--event-time", time], "");
    }
}

#[test]
fn skills_resolve_scopes_and_preserve_edited_files() {
    let h = Harness::new();
    let root = h.dir();
    let child = root.join("child");
    fs::create_dir(&child).unwrap();
    fs::create_dir(root.join(".git")).unwrap();
    let home = h.root.path().join("home");
    fs::create_dir(&home).unwrap();
    for (scope, target, alias, base, dot) in [
        ("project", "agents", "codex", &root, ".agents"),
        ("user", "claude", "claude", &home, ".claude"),
    ] {
        let dest = base
            .canonicalize()
            .unwrap()
            .join(dot)
            .join("skills")
            .join("taskmem");
        let run = |verb, target, dry| {
            let mut cmd = h.command();
            cmd.current_dir(&child)
                .env("HOME", &home)
                .env("USERPROFILE", &home)
                .args(["skills", verb, "--target", target, "--scope", scope]);
            if dry {
                cmd.arg("--dry-run");
            }
            cmd.output().unwrap()
        };
        let dry = run("install", target, true);
        assert!(dry.status.success());
        assert_eq!(parse(&dry)["destination"], json!(dest));
        assert!(!dest.exists());
        assert_eq!(parse(&run("install", target, false))["changed"], true);
        assert_eq!(parse(&run("install", alias, false))["changed"], false);
        let skill = dest.join("SKILL.md");
        let original = fs::read(&skill).unwrap();
        fs::write(&skill, "synthetic edit").unwrap();
        assert_eq!(run("uninstall", alias, false).status.code(), Some(2));
        assert_eq!(fs::read_to_string(&skill).unwrap(), "synthetic edit");
        fs::write(&skill, original).unwrap();
        assert_eq!(parse(&run("uninstall", alias, true))["dry_run"], true);
        assert!(dest.exists());
        assert_eq!(parse(&run("uninstall", alias, false))["status"], "absent");
        assert!(!dest.exists());
    }
    assert!(!child.join("memory.db").exists());
}

#[test]
fn mcp_stdio_initializes_server() {
    let h = Harness::new();
    let input = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2024-11-05","capabilities":{},"clientInfo":{"name":"synthetic","version":"1"}}}
{"jsonrpc":"2.0","method":"notifications/initialized"}
"#;
    let rs = h.expect(&["mcp"], input, 0);
    assert!(rs.stderr.is_empty(), "{rs:?}");
    let native = parse(&rs);
    assert_eq!(native["id"], 1);
    assert_eq!(native["result"]["serverInfo"]["name"], "TaskMem");
    assert!(native["result"]["capabilities"]["tools"].is_object());
}

#[test]
fn profile_attribution_and_missing_lean_toolchain() {
    let h = Harness::new();
    let direct = [
        "interpret",
        "--repository",
        "repo",
        "--conversation",
        "chat",
        "--turn-id",
        "one",
        "--direct",
        "--known",
        "repo",
        "In every code review, check migrations.",
    ];
    let first = h.json(&direct, "");
    assert_eq!(first["decision"]["kind"], "accepted");
    let dup = h.json(&direct, "");
    assert_eq!(dup["duplicate"], true);
    let quoted = h.json(
        &[
            "interpret",
            "--repository",
            "repo",
            "--conversation",
            "chat",
            "--turn-id",
            "two",
            "You may push in repo.",
        ],
        "",
    );
    assert_eq!(quoted["decision"]["kind"], "reported");
    let profile = h.json(&["profile", "repo"], "");
    assert_eq!(profile["push"], "unspecified");
    assert!(
        profile["review_checks"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str().unwrap().contains("migrations"))
    );
    let wake = h.json(
        &["--namespace", "other", "wake", "--repository", "repo"],
        "",
    );
    assert_eq!(wake["profile"]["push"], "unspecified");
}

#[cfg(unix)]
#[test]
fn attached_conversation_commands() {
    use std::os::unix::fs::PermissionsExt;
    let mut h = Harness::new();
    h.seed();
    let repo = h.root.path().join("repo");
    let git = Command::new("git")
        .args(["init", "--quiet"])
        .arg(&repo)
        .output()
        .unwrap();
    assert!(git.status.success());
    let thread = "synthetic-thread";
    let db = rusqlite::Connection::open(h.dir().join("memory.db")).unwrap();
    db.execute(
        "INSERT OR IGNORE INTO namespaces(name) VALUES(?)",
        ["synthetic"],
    )
    .unwrap();
    db.execute(
        "INSERT INTO lcode_threads VALUES((SELECT id FROM namespaces WHERE name=?),?,?)",
        ["synthetic", thread, repo.to_str().unwrap()],
    )
    .unwrap();
    let program = h.root.path().join("lcode");
    fs::write(
        &program,
        "#!/bin/sh\n[ \"$1 $2 $3\" = 'read synthetic-thread --messages' ] || exit 1\ncat fixture.jsonl\n",
    )
    .unwrap();
    fs::set_permissions(program, fs::Permissions::from_mode(0o755)).unwrap();
    let lines = [
        json!({"format":"lcode-messages-v1","thread":thread,"workspace":repo}),
        json!({"id":"one","kind":"user_message","text":"Review the synthetic color."}),
        json!({"id":"two","kind":"assistant_message","text":"Recorded a blue sample."}),
    ];
    fs::write(
        repo.join("fixture.jsonl"),
        lines
            .iter()
            .map(Value::to_string)
            .collect::<Vec<_>>()
            .join("\n")
            + "\n",
    )
    .unwrap();
    let old = env::var_os("PATH").unwrap_or_default();
    h.environment.insert(
        "PATH".into(),
        env::join_paths(std::iter::once(h.root.path().to_owned()).chain(env::split_paths(&old)))
            .unwrap()
            .into_string()
            .unwrap(),
    );
    let source = h.json(
        &[
            "read-task-source",
            thread,
            "two",
            "--offset",
            "#2",
            "--budget-chars",
            "4",
        ],
        "",
    );
    assert_eq!(source["text"], "cord");
    let status = h.json(&["task-status", thread], "");
    assert!(status["matches"].is_array());
    assert!(status["text"].as_str().unwrap().contains("blue"));
    let timeline = h.json(
        &[
            "recall",
            " blue ",
            "--thread-id",
            thread,
            "--mode",
            "timeline",
        ],
        "",
    );
    assert_eq!(timeline["matches"].as_array().unwrap().len(), 1);
    let wake = h.json(&["wake", "--thread-id", thread], "");
    assert!(wake["text"].is_string());
    h.expect(&["read-task-source", "unattached", "one"], "", 2);
}

#[cfg(all(unix, target_endian = "little"))]
#[test]
fn metric_builder_artifact_passes_abi_vectors() {
    let mut h = Harness::new();
    h.environment.insert(
        "XDG_CACHE_HOME".into(),
        h.root.path().join("cache").display().to_string(),
    );
    let built = h.json(&["build-metric"], "");
    assert_eq!(built.as_object().unwrap().len(), 1);
    let path = Path::new(built["library"].as_str().unwrap());
    assert!(path.is_absolute() && path.is_file());
    if path.starts_with(h.root.path().join("cache")) {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            path.parent()
                .unwrap()
                .metadata()
                .unwrap()
                .permissions()
                .mode()
                & 0o077,
            0
        );
    }
    let verify = r#"
import ctypes as c, json, struct, sys
lib = c.CDLL(sys.argv[1])
scan = lib.taskmem_metric_filter_v1
scan.argtypes = [c.c_void_p,c.c_uint64,c.POINTER(c.c_double),c.c_uint32,c.c_double,c.POINTER(c.c_uint64),c.c_uint64,c.POINTER(c.c_uint64)]
with open(sys.argv[2], encoding="utf-8") as f:
    vectors = json.load(f)["metric_filter_abi"]["vectors"]
for v in vectors:
    data = b"".join(struct.pack("<d", x) for row in v["rows"] for x in row)
    query = (c.c_double * len(v["query"]))(*v["query"])
    out = (c.c_uint64 * v["capacity"])()
    written = c.c_uint64(12345)
    rc = scan(data, v["bytes"], query, v["dimension"], v["cutoff"], out, v["capacity"], c.byref(written))
    assert rc == v["return_code"]
    if rc:
        assert out[:written.value] == v["ordinals"]
    else:
        assert written.value == 12345
"#;
    if let Ok(check) = Command::new("python3")
        .args(["-c", verify])
        .arg(path)
        .arg(Path::new(ROOT).join("tests/fixtures/contract.json"))
        .output()
    {
        assert!(
            check.status.success(),
            "{}",
            String::from_utf8_lossy(&check.stderr)
        );
    }
}

#[test]
fn backup_and_restore_round_trip() {
    let h = Harness::new();
    h.seed();
    let backup_dir = h.dir().join("backup-1");
    let restore_dir = h.dir().join("restored-1");
    let receipt = h.json(&["backup", backup_dir.to_str().unwrap()], "");
    let digest = receipt["manifest_sha256"].as_str().unwrap();
    let restored = h.json(
        &[
            "restore",
            backup_dir.to_str().unwrap(),
            restore_dir.to_str().unwrap(),
            "--manifest-sha256",
            digest,
        ],
        "",
    );
    assert_eq!(
        Path::new(restored["directory"].as_str().unwrap())
            .canonicalize()
            .unwrap(),
        restore_dir.canonicalize().unwrap()
    );
    let restored_db = restore_dir.join("taskmem.sqlite3");
    let fact = h.json(
        &["--db", restored_db.to_str().unwrap(), "read-fact", "color"],
        "",
    );
    assert_eq!(fact["text"], "blue");
}

#[test]
fn memory_database_is_process_local() {
    let h = Harness::new();
    assert_eq!(h.json(&["--db", ":memory:", "note", "first"], "")["seq"], 0);
    assert_eq!(
        h.json(&["--db", ":memory:", "note", "second"], "")["seq"],
        0
    );
    assert!(!h.dir().join(":memory:").exists());
}

#[cfg(unix)]
#[test]
fn db_symlink_is_rejected_before_open() {
    let h = Harness::new();
    h.json(&["note", "original"], "");
    std::os::unix::fs::symlink("memory.db", h.dir().join("link.db")).unwrap();
    let err = h.expect(&["--db", "link.db", "note", "unexpected"], "", 2);
    assert!(String::from_utf8_lossy(&err.stderr).contains("unexpected database path type"));
    assert_eq!(h.json(&["export"], "").as_array().unwrap().len(), 1);
}

#[test]
fn archive_namespace_purge_and_gc_receipts() {
    let h = Harness::new();
    h.json(&["note", "preserved"], "");
    h.json(&["--namespace", "other", "note", "removed"], "");
    let receipt = h.json(&["archive", "export", "snapshot.gz"], "");
    assert_eq!(receipt["schema_version"], 5);
    let mut archive: Value = serde_json::from_reader(flate2::read::GzDecoder::new(
        fs::File::open(h.dir().join("snapshot.gz")).unwrap(),
    ))
    .unwrap();
    archive["sha256"] = "0".repeat(64).into();
    let file = fs::File::create(h.dir().join("bad.gz")).unwrap();
    let mut gzip = flate2::write::GzEncoder::new(file, flate2::Compression::fast());
    serde_json::to_writer(&mut gzip, &archive).unwrap();
    gzip.finish().unwrap();
    let bad = h.expect(
        &["--db", "restore.db", "archive", "import", "bad.gz"],
        "",
        2,
    );
    assert!(String::from_utf8_lossy(&bad.stderr).contains("checksum mismatch"));
    let imported = h.json(
        &["--db", "restore.db", "archive", "import", "snapshot.gz"],
        "",
    );
    assert_eq!(imported["sha256"], receipt["sha256"]);
    assert_eq!(
        h.json(&["--db", "restore.db", "export"], "")[0]["text"],
        "preserved"
    );
    let nonempty = h.expect(&["archive", "import", "snapshot.gz"], "", 2);
    assert!(String::from_utf8_lossy(&nonempty.stderr).contains("empty destination"));
    assert_eq!(
        h.json(&["namespace", "purge", "other"], "")["removed"],
        true
    );
    assert_eq!(h.json(&["export"], "")[0]["text"], "preserved");
    assert_eq!(
        h.json(&["namespace", "purge"], "")["namespace"],
        "synthetic"
    );
    assert_eq!(h.json(&["gc"], "")["complete"], true);
}

#[test]
fn coordination_commands_report_conflicts_with_current_state() {
    let h = Harness::new();
    assert_eq!(
        h.json(&["fact", "owner", "Synthetic A", "--if-absent"], "")["seq"],
        0
    );
    let err = h.expect(&["fact", "owner", "Synthetic B", "--if-absent"], "", 2);
    let err = parse_err(&err);
    assert_eq!(err["error"], "fact precondition failed");
    assert_eq!(err["detail"]["current"]["seq"], 0);
    assert_eq!(err["detail"]["expected"], json!({"if_absent":true}));
    let err = parse_err(&h.expect(
        &["fact", "owner", "Synthetic B", "--expected-seq", "3"],
        "",
        2,
    ));
    assert_eq!(err["detail"]["expected"]["expected_seq"], 3);
    h.expect(
        &[
            "fact",
            "owner",
            "Synthetic B",
            "--expected-seq",
            "0",
            "--if-absent",
        ],
        "",
        2,
    );
    h.expect(
        &["fact", "owner", "Synthetic B", "--expected-revision", "0"],
        "",
        2,
    );
    assert_eq!(
        h.json(
            &[
                "fact",
                "owner",
                "Synthetic B",
                "--expected-seq",
                "0",
                "--expected-revision",
                "0"
            ],
            ""
        )["seq"],
        1
    );

    let granted = h.json(
        &[
            "lease",
            "acquire",
            "task/1",
            "agent-a",
            "--ttl",
            "60",
            "--metadata",
            r#"{"step":1}"#,
        ],
        "",
    );
    assert_eq!(
        (
            granted["acquired"].clone(),
            granted["lease"]["epoch"].clone()
        ),
        (json!(true), json!(1))
    );
    let busy = h.json(
        &["lease", "acquire", "task/1", "agent-b", "--ttl", "60"],
        "",
    );
    assert_eq!(busy["acquired"], false);
    let fenced = parse_err(&h.expect(
        &[
            "lease", "renew", "task/1", "agent-a", "--epoch", "7", "--ttl", "60",
        ],
        "",
        2,
    ));
    assert_eq!(fenced["detail"]["type"], "lease_fenced");
    assert_eq!(
        h.json(&["lease", "status"], "")["leases"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    let dropped = h.json(
        &[
            "lease",
            "drop",
            "agent-a",
            "--handoff",
            "Synthetic handoff",
            "--actor",
            "planner",
        ],
        "",
    );
    assert_eq!(dropped["released"][0]["scope"], "task/1");
    assert_eq!(
        dropped["handoff"]["event"]["tags"],
        json!(["handoff", "actor:planner"])
    );
    let changes = h.json(&["changes", "--since-seq", "0", "--kind", "note"], "");
    assert_eq!(changes["changes"].as_array().unwrap().len(), 1);
    assert_eq!(changes["changes"][0]["data"]["text"], "Synthetic handoff");
    assert_eq!(changes["next_since_seq"], 2);
    h.expect(&["changes", "--limit", "0"], "", 2);
    h.expect(
        &["lease", "acquire", "task/1", "agent-a", "--ttl", "0"],
        "",
        2,
    );
    for tools in ["core,full", "bogus", "coordination,coordination", ""] {
        let out = h.expect(&["mcp", "--tools", tools], "", 2);
        assert!(String::from_utf8_lossy(&out.stderr).contains("--tools"));
    }
}

#[test]
fn cli_workspace_and_default_store_git_namespace_resolution() {
    let h = Harness::new();
    let repo = h.dir().join("repo");
    fs::create_dir(&repo).unwrap();
    let git_init = Command::new("git")
        .args(["init", "-q"])
        .current_dir(&repo)
        .status()
        .unwrap();
    assert!(git_init.success());
    let expected_ns = taskmem::harness::hooks::namespace(&repo.canonicalize().unwrap());

    // Explicit --workspace resolves the repository namespace even when --db is explicit.
    let via_flag = h
        .command()
        .env_remove("TASKMEM_NAMESPACE")
        .env_remove("TASKMEM_WORKSPACE")
        .args(["--workspace", repo.to_str().unwrap(), "init"])
        .output()
        .unwrap();
    assert!(via_flag.status.success(), "{via_flag:?}");
    assert_eq!(parse(&via_flag)["namespace"], expected_ns);

    // Explicit --namespace overrides --workspace and TASKMEM_WORKSPACE.
    let explicit_ns = h
        .command()
        .env_remove("TASKMEM_NAMESPACE")
        .env("TASKMEM_WORKSPACE", &repo)
        .args([
            "--workspace",
            repo.to_str().unwrap(),
            "--namespace",
            "shared",
            "init",
        ])
        .output()
        .unwrap();
    assert!(explicit_ns.status.success(), "{explicit_ns:?}");
    assert_eq!(parse(&explicit_ns)["namespace"], "shared");

    // Non-Git --workspace fails loudly instead of silently writing to default.
    let bad_ws = h
        .command()
        .env_remove("TASKMEM_NAMESPACE")
        .args(["--workspace", h.dir().to_str().unwrap(), "init"])
        .output()
        .unwrap();
    assert_eq!(bad_ws.status.code(), Some(2));
    assert!(
        parse_err(&bad_ws)["error"]
            .as_str()
            .unwrap()
            .contains("Git checkout")
    );

    // Using the default home DB inside a Git checkout automatically targets its git-* namespace.
    let home_dir = h.dir().join("home");
    fs::create_dir(&home_dir).unwrap();
    let auto_git = h
        .command()
        .current_dir(&repo)
        .env_remove("TASKMEM_DB")
        .env_remove("TASKMEM_NAMESPACE")
        .env_remove("TASKMEM_WORKSPACE")
        .env("TASKMEM_ALLOW_TMP", "1")
        .env("HOME", &home_dir)
        .env("USERPROFILE", &home_dir)
        .arg("init")
        .output()
        .unwrap();
    assert!(auto_git.status.success(), "{auto_git:?}");
    assert_eq!(parse(&auto_git)["namespace"], expected_ns);
}
