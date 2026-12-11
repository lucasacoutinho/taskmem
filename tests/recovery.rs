//! Crash/reopen acceptance. For an independently built artifact, supply its absolute
//! TASKMEM_RECOVERY_BIN and the build receipt's TASKMEM_RECOVERY_SHA256 together.
#[cfg(all(unix, feature = "failpoints"))]
#[path = "recovery/arena.rs"]
mod arena;
#[path = "recovery/driver.rs"]
mod driver;
#[cfg(all(unix, feature = "failpoints"))]
#[path = "recovery/locks.rs"]
mod locks;
#[cfg(feature = "failpoints")]
#[path = "recovery/snapshot.rs"]
mod snapshot;
use driver::*;
#[cfg(feature = "failpoints")]
use serde_json::Value;
use serde_json::json;
use tempfile::tempdir;

#[test]
fn receipt_received() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let mut server = Mcp::open(root);
    let input = json!({"text":"synthetic committed note","idempotency_key":"receipt"});
    let receipt = server.call("note", input.clone());
    assert_eq!(receipt["duplicate"], false);
    assert!(receipt["event"].get("text").is_none());
    let mut persisted = receipt["event"].clone();
    persisted["text"] = input["text"].clone();
    // The driver has received an entire success frame; the process is still serving.
    server.child.kill();
    let mut reopened = Mcp::open(root);
    let duplicate = reopened.call("note", input);
    assert_eq!(duplicate["duplicate"], true);
    assert_eq!(duplicate["event"], receipt["event"]);
    let readers = std::thread::scope(|scope| {
        let other = scope.spawn(|| run(root, &["export"]));
        (run(root, &["export"]), other.join().unwrap())
    });
    for events in [readers.0, readers.1] {
        assert_eq!(events, json!([persisted]));
    }
    reopened.child.kill();
}

#[cfg(all(unix, not(feature = "failpoints")))]
#[test]
fn posix_arena_live() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    model(root);
    assert_eq!(run(root, G1)["version"], 1);
    let mut server = Mcp::open(root);
    let args = json!({"name":"port","expected_version":1,"event":0});
    let receipt = server.call("model_advance", args.clone());
    assert_eq!(receipt["version"], 2);
    assert_eq!(receipt["duplicate"], false);
    let half = std::fs::read(arena_file(root)).unwrap();
    assert_eq!(&half[46..48], &[0, 2]);
    assert_eq!(hex::encode(&half[48..60]), "5aaf1e183f1faf12c327dc2f");
    server.child.kill();
    let mut reopened = Mcp::open(root);
    let replay = reopened.call("model_advance", args);
    assert_eq!(replay["version"], 2);
    assert_eq!(replay["duplicate"], true);
    assert_eq!(std::fs::read(arena_file(root)).unwrap(), half);
    reopened.child.kill();
}

#[test]
fn pinned_read_rejects_edited_revision() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let first = run(root, &["fact", "color", "amber"]);
    let mut reader = Mcp::open(root);
    let pin = reader.call("lookup", json!({"keys":["color"]}))["revision"].clone();
    run(root, &["fact", "color", "blue"]);
    assert_eq!(
        reader.call("lookup", json!({"keys":["color"],"revision":pin}))["answer"]["color"],
        "amber"
    );
    assert_eq!(
        reader.call("lookup", json!({"keys":["color"]}))["answer"]["color"],
        "blue"
    );
    run(root, &["revise", &first["seq"].to_string(), "green"]);
    let out = command(root, &["lookup", "color", "--revision", &pin.to_string()])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("revision invalidated"));
    reader.child.kill();
}

#[cfg(feature = "failpoints")]
use driver::faults::*;

#[cfg(feature = "failpoints")]
#[test]
fn control_rejects_invalid_plans_before_open() {
    use std::io::{Read, Write};
    let dir = tempdir().unwrap();
    for (selector, plan) in [
        ("missing", Value::Null),
        ("receipt_received", Value::Null),
        (
            "sql_before_commit",
            json!({"actor":"writer","rules":[rule("sql_before_commit",json!("fail(EIO)"))]}),
        ),
        (
            "arena_successor_write",
            json!({"actor":"writer","rules":[rule("arena_successor_write",json!({"prefix":65}))]}),
        ),
        (
            "arena_repair_sync",
            json!({"actor":"writer","rules":[rule("arena_repair_sync",json!("zero_progress"))]}),
        ),
        ("sql_before_commit", Value::Null),
    ] {
        let mut cmd = command(dir.path(), &["note", "synthetic"]);
        cmd.env("TASKMEM_TEST_FAILPOINT", selector);
        if plan.is_null() {
            let out = cmd.output().unwrap();
            assert!(!out.status.success());
            assert!(out.stdout.is_empty());
        } else {
            let (mut c, mut control, diagnostics) = controlled(cmd);
            writeln!(control, "{plan}").unwrap();
            assert!(
                diagnostics
                    .recv_timeout(WAIT)
                    .unwrap()
                    .contains("invalid recovery control")
            );
            assert_eq!(c.0.wait().unwrap().code(), Some(1));
            let mut output = Vec::new();
            c.0.stdout
                .as_mut()
                .unwrap()
                .read_to_end(&mut output)
                .unwrap();
            assert!(output.is_empty());
        }
        assert!(!dir.path().join("store").exists());
    }
}

#[cfg(feature = "failpoints")]
fn lost_note(point: &str, committed: bool) {
    for keyed in [true, false] {
        let dir = tempdir().unwrap();
        let root = dir.path();
        let prior = run(root, &["note", "prior"]);
        let mut args = vec!["note", "new"];
        if keyed {
            args.extend(["--idempotency-key", "lost"]);
        }
        let mut actor = Actor::start(
            root,
            "writer",
            &args,
            vec![rule(point, json!("continue"))],
            None,
        );
        actor.at(point);
        actor.child.kill();
        let events = run(root, &["export"]);
        assert_eq!(events[0], prior["event"]);
        assert_eq!(events.as_array().unwrap().len(), 1 + usize::from(committed));
        let retry = run(root, &args);
        assert_eq!(retry["duplicate"], keyed && committed);
        if committed && keyed {
            assert_eq!(retry["event"], events[1]);
        }
        assert_eq!(
            run(root, &["export"]).as_array().unwrap().len(),
            2 + usize::from(committed && !keyed)
        );
    }
}
#[cfg(feature = "failpoints")]
#[test]
fn sql_before_commit() {
    lost_note("sql_before_commit", false)
}
#[cfg(feature = "failpoints")]
#[test]
fn sql_after_commit() {
    lost_note("sql_after_commit", true)
}

#[cfg(all(unix, feature = "failpoints"))]
#[test]
fn arena_after_sync_lost_reply() {
    arena::lost("arena_after_sync")
}
#[cfg(all(unix, feature = "failpoints"))]
#[test]
fn arena_sync_precedes_receipt() {
    arena::fresh_errors()
}

#[cfg(feature = "failpoints")]
fn index_rename(point: &str) {
    let dir = tempdir().unwrap();
    let root = dir.path();
    run(root, &["note", "synthetic needle"]);
    let args = [
        "consolidate",
        "--clusters",
        "1",
        "--epochs",
        "1",
        "--seed",
        "0",
    ];
    let recall = ["recall", "needle", "--mode", "metric"];
    let reference = run(root, &recall)["matches"].clone();
    assert!(reference.as_array().is_some_and(|a| !a.is_empty()));
    let mut actor = Actor::start(
        root,
        "builder",
        &args,
        vec![rule(point, json!("continue"))],
        None,
    );
    actor.at(point);
    actor.child.kill();
    let published: Vec<_> = std::fs::read_dir(root.join("store.sidecars"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|s| s == "tmidx"))
        .collect();
    assert_eq!(published.len(), usize::from(point == "index_after_rename"));
    if let Some(path) = published.first() {
        let bytes = std::fs::read(path).unwrap();
        assert!(
            path.file_name()
                .unwrap()
                .to_str()
                .unwrap()
                .contains(&taskmem::features::digest::sha256_hex(&bytes))
        );
        assert!(bytes.starts_with(b"TMIDX001"));
    }
    let reopened = run(root, &recall);
    assert!(
        reopened["retrieval"]["index_status"]
            .as_str()
            .unwrap()
            .contains("fallback")
    );
    let items = reopened["matches"].clone();
    assert_eq!(items[0]["id"], reference[0]["id"]);
    assert_eq!(items[0]["text"], reference[0]["text"]);
    run(root, &args);
    let published = run(root, &recall);
    assert_eq!(published["retrieval"]["index_status"], "fresh");
    assert_eq!(published["matches"], reference);
}
#[cfg(feature = "failpoints")]
fn skill_publication(point: &str, published: bool) {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let args = [
        "skills", "install", "--target", "codex", "--scope", "project",
    ];
    std::fs::write(root.join("unrelated"), b"keep").unwrap();
    let mut actor = Actor::start(
        root,
        "installer",
        &args,
        vec![rule(point, json!("continue"))],
        None,
    );
    actor.at(point);
    actor.child.kill();
    let dest = root.join(".agents/skills/taskmem");
    assert_eq!(dest.exists(), published);
    if published {
        assert!(dest.join(".taskmem-manifest.json").is_file());
    }
    assert_eq!(run(root, &args)["changed"], !published);
    std::fs::write(dest.join("SKILL.md"), b"edited").unwrap();
    assert!(!command(root, &args).output().unwrap().status.success());
    assert_eq!(std::fs::read(dest.join("SKILL.md")).unwrap(), b"edited");
    assert_eq!(std::fs::read(root.join("unrelated")).unwrap(), b"keep");
}

#[cfg(feature = "failpoints")]
#[test]
fn index_before_rename() {
    index_rename("index_before_rename")
}
#[cfg(feature = "failpoints")]
#[test]
fn index_after_rename() {
    index_rename("index_after_rename")
}
#[cfg(feature = "failpoints")]
#[test]
fn skill_before_publish() {
    skill_publication("skill_before_publish", false)
}
#[cfg(feature = "failpoints")]
#[test]
fn skill_after_publish() {
    skill_publication("skill_after_publish", true)
}
#[cfg(all(unix, feature = "failpoints"))]
#[test]
fn arena_before_write() {
    arena::lost("arena_before_write")
}
#[cfg(all(unix, feature = "failpoints"))]
#[test]
fn arena_torn_write() {
    arena::lost("arena_torn_write")
}
#[cfg(all(unix, feature = "failpoints"))]
#[test]
fn arena_before_sync() {
    arena::lost("arena_before_sync")
}

#[test]
fn backup_uses_existing_source_and_restores_into_a_new_directory() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    for db in ["store", "missing/typo"] {
        let out = command(root, &["--db", db, "backup", "out"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert!(std::fs::read_dir(root).unwrap().next().is_none());
    }
    run(root, &["init"]);
    let hash = run(root, &["backup", "out"])["manifest_sha256"]
        .as_str()
        .unwrap()
        .to_owned();
    assert_eq!(
        run(
            root,
            &["restore", "out", "restored", "--manifest-sha256", &hash]
        )["manifest_sha256"],
        hash
    );
    assert_eq!(
        run(root, &["--db", "restored/taskmem.sqlite3", "export"]),
        json!([])
    );
    assert!(
        !command(
            root,
            &["restore", "out", "restored", "--manifest-sha256", &hash]
        )
        .output()
        .unwrap()
        .status
        .success()
    );
}

#[cfg(not(feature = "failpoints"))]
#[test]
fn shipping_ignores_an_unarmed_selector() {
    let dir = tempdir().unwrap();
    let out = command(dir.path(), &["note", "synthetic"])
        .env("TASKMEM_TEST_FAILPOINT", "invalid")
        .output()
        .unwrap();
    assert!(out.status.success());
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&out.stdout).unwrap()["duplicate"],
        false
    );
}

#[cfg(unix)]
#[test]
fn corrupt_or_conflicting_halves_refuse_to_advance() {
    use std::fs;
    let dir = tempdir().unwrap();
    let root = dir.path();
    model(root);
    run(root, G1);
    let file = arena_file(root);
    let mut tie = fs::read(&file).unwrap();
    tie.copy_within(64..128, 0);
    fs::write(&file, &tie).unwrap();
    assert_eq!(run(root, G1)["duplicate"], true);
    assert_eq!(fs::read(&file).unwrap(), tie);
    for position in [47, 48, 60] {
        let mut bad = tie.clone();
        if position == 60 {
            bad[60] ^= 1;
            bad[124] ^= 1;
        } else {
            bad[position] ^= 1;
            let crc = crc32c::crc32c(&bad[..60]);
            bad[60..64].copy_from_slice(&crc.to_le_bytes());
        }
        fs::write(&file, &bad).unwrap();
        for args in [
            &["model-read", "port"][..],
            &["model-advance", "port", "1", "0"],
        ] {
            let out = command(root, args).output().unwrap();
            assert_eq!(out.status.code(), Some(2));
            assert!(out.stdout.is_empty());
            let diagnostic = String::from_utf8(out.stderr).unwrap();
            assert!(
                diagnostic.contains(if position == 60 {
                    "no valid register arena slot"
                } else {
                    "conflicting register arena slots"
                }),
                "{diagnostic}"
            );
        }
        assert_eq!(fs::read(&file).unwrap(), bad);
    }
}

#[cfg(feature = "failpoints")]
#[test]
fn sql_model_commit_replays_same_version_and_payload() {
    for (point, version) in [("sql_before_commit", 0), ("sql_after_commit", 2)] {
        let dir = tempdir().unwrap();
        let root = dir.path();
        run(
            root,
            &["model-create", "total", "temporal", r#"{"kind":"sum"}"#],
        );
        let args = ["model-advance-batch", "total", "0", "[1,2]"];
        let mut a = Actor::start(
            root,
            "writer",
            &args,
            vec![rule(point, json!("continue"))],
            None,
        );
        a.at(point);
        a.child.kill();
        assert_eq!(run(root, &["model-read", "total"])["version"], version);
        let first = run(root, &args);
        assert_eq!(first["duplicate"], version == 2);
        let replay = run(root, &args);
        assert_eq!(replay["duplicate"], true);
        assert_eq!(replay["version"], 2);
        let final_read = run(root, &["model-read", "total"]);
        assert_eq!(final_read["version"], 2);
        assert_eq!(final_read["answer"]["output"], "3");
    }
}
