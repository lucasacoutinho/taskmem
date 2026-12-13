use serde_json::{Value, json};
use std::{cell::Cell, sync::Barrier, thread};
use taskmem::{
    domain::{ErrorClass, EventKind},
    service::{Note, Store, StoreConfig, coordination::Handoff},
    storage::{coordination::ChangeQuery, events::FactPrecondition},
};
use tempfile::tempdir;

thread_local! {
    static NOW: Cell<f64> = const { Cell::new(1_000.0) };
}
fn clock() -> f64 {
    NOW.with(Cell::get)
}
fn set_now(t: f64) {
    NOW.with(|n| n.set(t));
}
fn store() -> Store {
    Store::open_with_clock(StoreConfig::new(":memory:", "coord"), clock).unwrap()
}
fn fact(key: &str, text: &str, idem: Option<&str>) -> Note {
    Note {
        text: text.into(),
        kind: EventKind::Fact,
        key: Some(key.into()),
        source: Some("lane-a".into()),
        tags: vec![],
        pin: false,
        event_time: None,
        idempotency_key: idem.map(str::to_owned),
    }
}
fn note(text: &str) -> Note {
    Note {
        text: text.into(),
        kind: EventKind::Note,
        key: None,
        source: None,
        tags: vec![],
        pin: false,
        event_time: None,
        idempotency_key: None,
    }
}
fn at(seq: i64) -> Option<FactPrecondition> {
    Some(FactPrecondition::Current {
        seq: seq as u64,
        revision: None,
    })
}
fn query(since_seq: i64, limit: usize) -> ChangeQuery {
    ChangeQuery {
        since_seq,
        limit,
        ..ChangeQuery::default()
    }
}

#[test]
fn conditional_fact_writes_compare_and_set() {
    let mut s = store();
    let first = s
        .note_if(
            &fact("owner", "lane-a", None),
            Some(FactPrecondition::Absent),
        )
        .unwrap();
    assert_eq!(first["seq"], 0);
    let err = s
        .note_if(
            &fact("owner", "lane-b", None),
            Some(FactPrecondition::Absent),
        )
        .unwrap_err();
    assert_eq!(err.class, ErrorClass::Conflict);
    assert!(
        !err.message.contains("lane-a"),
        "stored value leaked into the message"
    );
    let detail = *err.detail.unwrap();
    assert_eq!(detail["type"], "fact_precondition_failed");
    assert_eq!(
        detail["current"],
        json!({"seq":0,"revision":0,"value":"lane-a","source":"lane-a"})
    );
    let second = s.note_if(&fact("owner", "lane-b", None), at(0)).unwrap();
    assert_eq!(second["seq"], 1);
    assert_eq!(second["event"]["supersedes"], first["id"]);
    let stale = s
        .note_if(&fact("owner", "lane-c", None), at(0))
        .unwrap_err();
    assert_eq!(stale.detail.unwrap()["current"]["seq"], 1);
    let missing = s.note_if(&fact("other", "x", None), at(0)).unwrap_err();
    assert_eq!(missing.detail.unwrap()["current"], Value::Null);
    // History stays append-only: both versions remain exportable.
    assert_eq!(s.export().unwrap().len(), 2);
    // A failed precondition writes nothing.
    assert_eq!(s.changes(&query(-1, 10), true).unwrap()["head_seq"], 1);
    let err = s
        .note_if(&note("plain"), Some(FactPrecondition::Absent))
        .unwrap_err();
    assert_eq!(err.class, ErrorClass::Invalid);
}

#[test]
fn conditional_writes_detect_in_place_revisions() {
    let mut s = store();
    s.note_if(&fact("plan", "v1", None), None).unwrap();
    let before = taskmem::storage::events::fact_version(s.raw_conn(), "coord", "plan")
        .unwrap()
        .unwrap();
    assert_eq!((before.seq, before.revision), (0, 0));
    s.revise(0, "v1 corrected").unwrap();
    let pinned = Some(FactPrecondition::Current {
        seq: before.seq,
        revision: Some(before.revision),
    });
    let err = s.note_if(&fact("plan", "v2", None), pinned).unwrap_err();
    let current = &err.detail.unwrap()["current"];
    assert_eq!(current["seq"], 0);
    assert!(current["revision"].as_i64().unwrap() > 0);
    assert_eq!(current["value"], "v1 corrected");
    // The sequence alone still matches: the revision is what catches the edit.
    s.note_if(&fact("plan", "v2", None), at(0)).unwrap();
}

#[test]
fn idempotent_retries_replay_before_the_precondition() {
    let mut s = store();
    let first = s
        .note_if(
            &fact("k", "a", Some("req-1")),
            Some(FactPrecondition::Absent),
        )
        .unwrap();
    let replay = s
        .note_if(
            &fact("k", "a", Some("req-1")),
            Some(FactPrecondition::Absent),
        )
        .unwrap();
    assert_eq!(replay["duplicate"], true);
    assert_eq!(replay["seq"], first["seq"]);
    let reused = s
        .note_if(
            &fact("k", "b", Some("req-1")),
            Some(FactPrecondition::Absent),
        )
        .unwrap_err();
    assert_eq!(reused.class, ErrorClass::Conflict);
    assert!(reused.detail.is_none());
}

#[test]
fn concurrent_conditional_writers_admit_exactly_one() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("memory.sqlite3");
    Store::open(StoreConfig::new(&db, "coord"))
        .unwrap()
        .note_if(&fact("leader", "none", None), None)
        .unwrap();
    let writers = 8;
    let barrier = Barrier::new(writers);
    let results: Vec<_> = thread::scope(|scope| {
        let handles: Vec<_> = (0..writers)
            .map(|i| {
                let (db, barrier) = (&db, &barrier);
                scope.spawn(move || {
                    let mut s = Store::open(StoreConfig::new(db, "coord")).unwrap();
                    barrier.wait();
                    s.note_if(&fact("leader", &format!("lane-{i}"), None), at(0))
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let won: Vec<_> = results.iter().filter(|r| r.is_ok()).collect();
    assert_eq!(won.len(), 1, "{results:?}");
    for lost in results.iter().filter_map(|r| r.as_ref().err()) {
        assert_eq!(lost.class, ErrorClass::Conflict);
        assert_eq!(lost.detail.as_ref().unwrap()["current"]["seq"], 1);
    }
}

#[test]
fn change_cursor_resumes_and_reports_truncation() {
    let mut s = store();
    for i in 0..5 {
        s.note(&note(&format!("n{i}"))).unwrap();
    }
    s.note_if(&fact("k", "v", None), None).unwrap();
    let page = s.changes(&query(-1, 2), false).unwrap();
    let seqs = |p: &Value| -> Vec<i64> {
        p["changes"]
            .as_array()
            .unwrap()
            .iter()
            .map(|c| c["cursor"].as_str().unwrap().parse().unwrap())
            .collect()
    };
    assert_eq!(seqs(&page), [0, 1]);
    assert_eq!(page["has_more"], true);
    assert_eq!(page["truncated"], false);
    assert_eq!(page["next_since_seq"], 1);
    assert_eq!(page["cursor"], "1");
    let c = &page["changes"][0];
    assert_eq!(c["name"], "taskmem.note.admitted");
    assert_eq!(c["data"]["text"], "n0");
    assert!(c["timestamp"].as_str().unwrap().ends_with('Z'));
    let rest = s.changes(&query(1, 10), false).unwrap();
    assert_eq!(seqs(&rest), [2, 3, 4, 5]);
    assert_eq!(rest["has_more"], false);
    assert_eq!(rest["next_since_seq"], 5);
    assert_eq!(rest["changes"][3]["name"], "taskmem.fact.admitted");
    let pointers = s.changes(&query(4, 10), true).unwrap();
    assert_eq!(
        pointers["changes"][0]["data"],
        json!({"id":6,"seq":5,"kind":"fact","key":"k","active":true})
    );
    // Filters skip to the head so pollers do not rescan unmatched events.
    let filtered = s
        .changes(
            &ChangeQuery {
                keys: vec!["k".into()],
                limit: 10,
                ..ChangeQuery::default()
            },
            true,
        )
        .unwrap();
    assert_eq!(seqs(&filtered), [5]);
    assert_eq!(filtered["next_since_seq"], 5);
    let ahead = s.changes(&query(99, 10), true).unwrap();
    assert_eq!(ahead["truncated"], true);
    assert_eq!(ahead["changes"], json!([]));
    assert_eq!(ahead["next_since_seq"], 5);
    let idle = s.changes(&query(5, 10), true).unwrap();
    assert_eq!(
        (idle["truncated"].clone(), idle["has_more"].clone()),
        (json!(false), json!(false))
    );
    let state = idle["state_version"].as_i64().unwrap();
    s.redact(0).unwrap();
    let after = s.changes(&query(-1, 1), false).unwrap();
    assert_eq!(after["changes"][0]["data"]["kind"], "redacted");
    assert!(after["state_version"].as_i64().unwrap() > state);
    assert!(s.changes(&query(-2, 1), true).is_err());
    assert!(s.changes(&query(0, 0), true).is_err());
}

#[test]
fn leases_fence_with_monotonic_epochs() {
    set_now(1_000.0);
    let mut s = store();
    let a = s
        .lease_acquire("repo/main", "lane-a", 30.0, Some(&json!({"task":"t1"})))
        .unwrap();
    assert_eq!(a["acquired"], true);
    assert_eq!(a["lease"]["epoch"], 1);
    assert_eq!(a["lease"]["expires_at_ms"], 1_030_000);
    let busy = s.lease_acquire("repo/main", "lane-b", 30.0, None).unwrap();
    assert_eq!(busy["acquired"], false);
    assert_eq!(busy["lease"]["holder"], "lane-a");
    set_now(1_010.0);
    let again = s.lease_acquire("repo/main", "lane-a", 30.0, None).unwrap();
    assert_eq!(
        (again["extended"].clone(), again["lease"]["epoch"].clone()),
        (json!(true), json!(1))
    );
    assert_eq!(again["lease"]["metadata"], json!({"task":"t1"}));
    let renewed = s.lease_renew("repo/main", "lane-a", 1, 60.0).unwrap();
    assert_eq!(renewed["lease"]["expires_at_ms"], 1_070_000);
    let wrong = s.lease_renew("repo/main", "lane-b", 1, 60.0).unwrap_err();
    assert_eq!(wrong.detail.unwrap()["type"], "lease_fenced");
    set_now(1_070.0);
    let expired = s.lease_renew("repo/main", "lane-a", 1, 60.0).unwrap_err();
    assert_eq!(expired.detail.unwrap()["type"], "lease_expired");
    assert_eq!(
        s.lease_status(None, None, false).unwrap()["leases"],
        json!([])
    );
    assert_eq!(
        s.lease_status(None, None, true).unwrap()["leases"][0]["expired"],
        true
    );
    let reclaimed = s.lease_acquire("repo/main", "lane-b", 30.0, None).unwrap();
    assert_eq!(reclaimed["lease"]["epoch"], 2);
    assert_eq!(reclaimed["reclaimed_from"], "lane-a");
    let stale = s.lease_release("repo/main", "lane-a", 1).unwrap_err();
    assert_eq!(stale.detail.unwrap()["current"]["holder"], "lane-b");
    assert_eq!(
        s.lease_release("repo/main", "lane-b", 2).unwrap()["released"],
        true
    );
    assert_eq!(
        s.lease_release("repo/main", "lane-b", 2).unwrap()["released"],
        false
    );
    let next = s.lease_acquire("repo/main", "lane-a", 30.0, None).unwrap();
    assert_eq!(
        next["lease"]["epoch"], 3,
        "release keeps the epoch high-water mark"
    );
    assert!(s.lease_acquire("", "lane-a", 30.0, None).is_err());
    assert!(s.lease_acquire("x", "lane-a", 0.0, None).is_err());
    assert!(s.lease_acquire("x", "lane-a", 86_401.0, None).is_err());
    assert!(
        s.lease_acquire("x", "lane-a", 1.0, Some(&json!([1])))
            .is_err()
    );
}

#[test]
fn drop_releases_every_lease_and_writes_a_handoff_atomically() {
    set_now(2_000.0);
    let mut s = store();
    for scope in ["b", "a"] {
        s.lease_acquire(scope, "lane-a", 30.0, None).unwrap();
    }
    s.lease_acquire("c", "lane-b", 30.0, None).unwrap();
    let handoff = Handoff {
        text: "parser half done; resume at tokenizer".into(),
        session: Some("s-1".into()),
        ..Handoff::default()
    };
    let out = s.drop_leases("lane-a", Some(&handoff)).unwrap();
    assert_eq!(
        out["released"],
        json!([{"scope":"a","epoch":1},{"scope":"b","epoch":1}])
    );
    assert_eq!(
        out["handoff"]["event"]["tags"],
        json!(["handoff", "actor:lane-a", "session:s-1"])
    );
    let left = s.lease_status(None, None, true).unwrap();
    assert_eq!(left["leases"].as_array().unwrap().len(), 1);
    assert_eq!(left["leases"][0]["holder"], "lane-b");
    // An invalid handoff fails before any lease is released.
    let bad = Handoff {
        text: "x".into(),
        session: Some("s".repeat(91)),
        ..Handoff::default()
    };
    assert!(s.drop_leases("lane-b", Some(&bad)).is_err());
    assert_eq!(
        s.lease_status(Some("c"), None, false).unwrap()["leases"][0]["holder"],
        "lane-b"
    );
    let plain = s.drop_leases("lane-b", None).unwrap();
    assert_eq!(plain["handoff"], Value::Null);
    assert_eq!(
        s.drop_leases("nobody", None).unwrap()["released"],
        json!([])
    );
}

#[test]
fn leases_stay_out_of_evidence_and_upgrade_lazily() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("memory.sqlite3");
    let mut s = Store::open(StoreConfig::new(&db, "coord")).unwrap();
    s.note(&note("evidence about parsers")).unwrap();
    assert_eq!(s.stats().unwrap()["schema_version"], 5);
    s.lease_status(None, None, true).unwrap();
    s.changes(&query(-1, 5), true).unwrap();
    assert_eq!(
        s.stats().unwrap()["schema_version"],
        5,
        "reads never upgrade"
    );
    s.lease_acquire(
        "parsers",
        "lane-zebra",
        30.0,
        Some(&json!({"why":"parsers"})),
    )
    .unwrap();
    assert_eq!(s.stats().unwrap()["schema_version"], 6);
    let wake = s.wake(4_000, Some("parsers")).unwrap().to_string();
    assert!(!wake.contains("lane-zebra"));
    let recall = s.recall("lane-zebra", 5, 4_000, "auto", false).unwrap();
    assert!(!recall.to_string().contains("lane-zebra"));
    assert_eq!(s.export().unwrap().len(), 1);
    let archive = dir.path().join("archive.json.gz");
    s.export_archive(&archive).unwrap();
    let restored = dir.path().join("restored.sqlite3");
    let r = Store::open(StoreConfig::new(&restored, "coord")).unwrap();
    r.import_archive(&archive).unwrap();
    assert_eq!(
        r.lease_status(None, None, true).unwrap()["leases"],
        json!([])
    );
    drop(r);
    drop(s);
    // A read-only handle can query changes and lease status without upgrading or failing.
    let mut ro = Store::open_read_only(&db, "coord").unwrap();
    assert_eq!(
        ro.lease_status(None, None, true).unwrap()["leases"][0]["epoch"],
        1
    );
    assert_eq!(ro.changes(&query(-1, 5), true).unwrap()["head_seq"], 0);
    assert!(ro.lease_acquire("p", "a", 10.0, None).is_err());
    drop(ro);
    // The upgraded file reopens, and purge removes its leases.
    let s = Store::open(StoreConfig::new(&db, "coord")).unwrap();
    assert_eq!(
        s.lease_status(None, None, true).unwrap()["leases"][0]["epoch"],
        1
    );
    s.purge_namespace("coord").unwrap();
    assert_eq!(
        s.lease_status(None, None, true).unwrap()["leases"],
        json!([])
    );
}
