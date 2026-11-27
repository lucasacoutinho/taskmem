use super::{driver::*, faults::*};
use serde_json::{Value, json};
use std::{fs, path::Path, time::Instant};
use taskmem::service::{RegisterPromotionMode, Store, StoreConfig};
use tempfile::tempdir;

const LOCKS: [&str; 6] = [
    "sql_writer_attempt",
    "sql_writer_acquired",
    "sql_writer_released",
    "arena_lock_attempt",
    "arena_lock_acquired",
    "arena_lock_released",
];
const PROMOTE: &[&str] = &["model-advance", "new", "0", "1"];
const BACKUP: &[&str] = &["backup", "bundle"];
fn seed(root: &Path) {
    model(root);
    run(root, G1);
    run(
        root,
        &["note", "capture anchor", "--idempotency-key", "anchor"],
    );
    let mut config = StoreConfig::new(root.join("store"), "default");
    config.register_promotion = RegisterPromotionMode::Off;
    let mut s = Store::open(config).unwrap();
    s.model_create("new", "register", &serde_json::from_str(SPEC).unwrap())
        .unwrap();
}
fn actor(root: &Path, backup: bool, mutation: Option<&str>) -> Actor {
    Actor::start(
        root,
        if backup { "B" } else { "P" },
        if backup { BACKUP } else { PROMOTE },
        LOCKS.map(|p| json!({"point":p})).to_vec(),
        mutation,
    )
}
fn pass(a: &mut Actor, p: &str) -> Value {
    let v = a.at(p);
    a.resume();
    v["detail"].clone()
}
fn arena_lock(a: &mut Actor) -> Value {
    let file = pass(a, "arena_lock_attempt");
    assert_eq!(pass(a, "arena_lock_acquired"), file);
    assert_eq!(pass(a, "arena_lock_released"), file);
    file
}
// Enter with the SQL writer acquired and paused. Names on the staged copy
// match the live store; inode identity distinguishes the two locks.
fn finish(a: &mut Actor, backup: bool, db: &Value) -> (Value, Value) {
    a.resume();
    let source = arena_lock(a);
    if backup {
        assert_ne!(arena_lock(a), source);
    }
    assert_eq!(&pass(a, "sql_writer_released"), db);
    if !backup {
        assert_eq!(arena_lock(a), source);
    }
    (source, a.end(0))
}
#[test]
fn recovery_promotion_locks() {
    for backup_first in [true, false] {
        let dir = tempdir().unwrap();
        let root = dir.path();
        seed(root);
        let mut winner = actor(root, backup_first, None);
        let db = pass(&mut winner, "sql_writer_attempt");
        assert_eq!(winner.at("sql_writer_acquired")["detail"], db);
        let mut loser = actor(root, !backup_first, None);
        assert_eq!(pass(&mut loser, "sql_writer_attempt"), db);
        let (first_file, first) = finish(&mut winner, backup_first, &db);
        assert_eq!(loser.at("sql_writer_acquired")["detail"], db);
        let (second_file, second) = finish(&mut loser, !backup_first, &db);
        assert_eq!(first_file, second_file);
        let (backup, advance) = if backup_first {
            (first, second)
        } else {
            (second, first)
        };
        assert_eq!(advance["version"], 1);
        assert_eq!(advance["duplicate"], false);
        let hash = backup["manifest_sha256"].as_str().unwrap();
        run(
            root,
            &["restore", "bundle", "restored", "--manifest-sha256", hash],
        );
        // Only the restore path is passed to the independent reader.
        let restored = root.join("restored");
        let read = |args: &[&str]| {
            let mut cmd = std::process::Command::new(super::driver::binary_path());
            let out = cmd
                .current_dir(&restored)
                .args(["--db", "taskmem.sqlite3"])
                .args(args)
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{}",
                String::from_utf8_lossy(&out.stderr)
            );
            serde_json::from_slice::<Value>(&out.stdout).unwrap()
        };
        assert_eq!(read(&["export"]), run(root, &["export"]));
        assert_eq!(
            read(&["model-read", "new"])["version"],
            u64::from(!backup_first)
        );
        assert_eq!(read(G1)["duplicate"], true);
        assert_eq!(read(PROMOTE)["duplicate"], !backup_first);
        assert_eq!(run(root, PROMOTE)["duplicate"], true);
    }
}
#[test]
fn inversion_is_rejected_at_real_first_attempt() {
    for invert_backup in [false, true] {
        let dir = tempdir().unwrap();
        seed(dir.path());
        let mut holder = actor(dir.path(), !invert_backup, None);
        pass(&mut holder, "sql_writer_attempt");
        holder.at("sql_writer_acquired");
        let mut bad = actor(dir.path(), invert_backup, Some("invert_locks"));
        assert_ne!(bad.at("arena_lock_attempt")["point"], "sql_writer_attempt");
        bad.child.kill();
        holder.child.kill();
    }
}
#[test]
fn backup_writer_busy_then_retry() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    seed(root);
    let mut holder = actor(root, true, None);
    let db = pass(&mut holder, "sql_writer_attempt");
    holder.at("sql_writer_acquired");
    let start = Instant::now();
    let mut loser = actor(root, false, None);
    pass(&mut loser, "sql_writer_attempt");
    let err = loser.end(1);
    assert_eq!(err["type"], "OperationalError");
    assert!(err["error"].as_str().unwrap().contains("locked"));
    assert!(start.elapsed() < WAIT);
    finish(&mut holder, true, &db);
    assert_eq!(run(root, PROMOTE)["duplicate"], false);
    assert_eq!(run(root, PROMOTE)["duplicate"], true);
}
#[test]
fn orphaned_allocation_never_overwrites_a_live_slot() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    seed(root);
    let mut p = Actor::start(
        root,
        "P",
        PROMOTE,
        vec![rule("sql_before_commit", json!("continue"))],
        None,
    );
    p.at("sql_before_commit");
    p.child.kill();
    assert_eq!(run(root, &["model-read", "new"])["version"], 0);
    assert_eq!(fs::metadata(arena_file(root)).unwrap().len(), 256);
    run(root, &["model-create", "other", "register", SPEC]);
    let other = ["model-advance", "other", "0", "0"];
    run(root, &other);
    assert_eq!(run(root, PROMOTE)["version"], 1);
    assert_eq!(run(root, PROMOTE)["duplicate"], true);
    assert_eq!(run(root, &other)["duplicate"], true);
    assert_eq!(run(root, G1)["duplicate"], true);
    assert_eq!(fs::metadata(arena_file(root)).unwrap().len(), 384);
}

#[test]
fn backup_releases_multiple_arenas_in_reverse_order() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    seed(root);
    run(
        root,
        &[
            "--namespace",
            "second",
            "model-create",
            "port",
            "register",
            SPEC,
        ],
    );
    let mut b = actor(root, true, None);
    let db = pass(&mut b, "sql_writer_attempt");
    assert_eq!(pass(&mut b, "sql_writer_acquired"), db);
    // One pair on the source, another during staged-image verification.
    for _ in 0..2 {
        let first = pass(&mut b, "arena_lock_attempt");
        assert_eq!(pass(&mut b, "arena_lock_acquired"), first);
        let second = pass(&mut b, "arena_lock_attempt");
        assert_ne!(first, second);
        assert_eq!(pass(&mut b, "arena_lock_acquired"), second);
        assert_eq!(pass(&mut b, "arena_lock_released"), second);
        assert_eq!(pass(&mut b, "arena_lock_released"), first);
    }
    assert_eq!(pass(&mut b, "sql_writer_released"), db);
    b.end(0);
}
