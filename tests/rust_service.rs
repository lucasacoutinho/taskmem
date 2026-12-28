use serde_json::{Value, json};
use taskmem::{
    domain::{Claim, ErrorClass, EventKind, RegisterPromotionMode},
    service::{Note, Store, StoreConfig},
};
use tempfile::tempdir;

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
fn spec() -> Value {
    json!({"family":"full","rho":"1/4","epsilon":"13/32","horizon":8})
}

#[test]
fn retries_are_bound_to_the_admitted_operation_across_reopen() {
    let tmp = tempdir().unwrap();
    let db = tmp.path().join("a.db");
    for (i, id) in ["A", "B"].iter().enumerate() {
        let mut s = Store::open(StoreConfig::new(&db, "scope")).unwrap();
        let r = s.fact("demo.port", "8443", Some(id)).unwrap();
        assert_eq!(r["id"], i + 1);
        assert_eq!(r["seq"], i);
        assert_eq!(r["duplicate"], false);
    }
    let mut s = Store::open_existing(&db, "scope").unwrap();
    for (i, id) in ["A", "B"].iter().enumerate() {
        let r = s.fact("demo.port", "8443", Some(id)).unwrap();
        assert_eq!(r["id"], i + 1);
        assert_eq!(r["duplicate"], true);
        assert_eq!(
            s.fact("demo.port", "changed", Some(id)).unwrap_err().class,
            ErrorClass::Conflict
        );
    }
    assert_eq!(s.fact("demo.port", "8443", None).unwrap()["id"], 2);
    assert_eq!(s.export().unwrap().len(), 2);
    let keys = vec!["demo.port".into()];
    assert_eq!(
        s.lookup(&keys, 1, Some(0)).unwrap()["evidence"][0]["source_id"],
        1
    );
    assert_eq!(
        s.lookup(&keys, 1, None).unwrap()["evidence"][0]["source_id"],
        2
    );
    assert_eq!(s.revise(0, "8080").unwrap()["changed"], true);
    assert_eq!(
        s.lookup(&keys, 1, Some(0)).unwrap_err().class,
        ErrorClass::StaleRevision
    );
    assert_eq!(
        s.fact("demo.port", "8443", Some("A")).unwrap_err().class,
        ErrorClass::Conflict
    );
    assert_eq!(s.redact(1).unwrap()["was_current_fact"], true);
    assert_eq!(s.read_fact("demo.port", 32).unwrap()["status"], "absent");
    assert_eq!(
        s.raw_conn()
            .query_row(
                "SELECT count(*) FROM event_fts WHERE event_fts MATCH '8443'",
                [],
                |r| r.get::<_, u64>(0)
            )
            .unwrap(),
        0
    );
    assert!(
        s.scrub().unwrap()["storage_scrub"]["complete"]
            .as_bool()
            .unwrap()
    );
}

#[test]
fn pinned_evidence_charges_each_inspected_key_once() {
    let mut s = Store::open_memory("e").unwrap();
    s.fact("key", "é🌱", None).unwrap();
    let r = s.read_fact("key", 1).unwrap();
    assert_eq!(r["status"], "abstain");
    assert_eq!(r["required_chars"], 2);
    assert_eq!(s.read_fact("key", 2).unwrap()["text"], "é🌱");
    let keys = vec!["missing".into(), "missing".into(), "key".into()];
    let r = s.lookup(&keys, 1, None).unwrap();
    assert_eq!(r["status"], "partial");
    assert_eq!(r["reads_used"], 1);
    assert_eq!(r["unresolved_keys"], json!(["key"]));
    assert!(r["answer"].is_null());
    let claims = [
        Claim::Exists {
            key: "key".into(),
            exists: true,
        },
        Claim::Equals {
            key: "key".into(),
            equals: "é🌱".into(),
        },
        Claim::Exists {
            key: "other".into(),
            exists: true,
        },
    ];
    let r = s.verify(&claims, 1, Some(0)).unwrap();
    assert_eq!(r["status"], "unresolved");
    assert_eq!(r["checks"].as_array().unwrap().len(), 2);
    let r = s.verify(&claims, 2, Some(0)).unwrap();
    assert_eq!(r["reason"], "counterexample");
    assert_eq!(r["reads_used"], 2);
    assert_eq!(s.verify(&[], 0, Some(-1)).unwrap()["answer"], true);
}

#[test]
fn summary_tree_rechecks_children_under_writer_lock() {
    let mut s = Store::open_memory("tree").unwrap();
    for t in ["one", "two", "three", "four"] {
        s.note(&note(t)).unwrap();
    }
    let tasks = s.nap(2).unwrap()["tasks"].as_array().unwrap().clone();
    assert_eq!(tasks.len(), 2);
    for task in tasks {
        let lo = task["lo"].as_i64().unwrap();
        s.merge(lo, lo + 1, "child", task["expected_digest"].as_str())
            .unwrap();
    }
    let parent = s.nap(1).unwrap()["tasks"][0].clone();
    assert_eq!(parent["hi"], 3);
    s.merge(0, 1, "new child", None).unwrap();
    assert_eq!(
        s.merge(0, 3, "parent", parent["expected_digest"].as_str())
            .unwrap_err()
            .class,
        ErrorClass::Conflict
    );
    s.merge(0, 3, "parent", None).unwrap();
    assert_eq!(s.zoom(0, Some(3)).unwrap()["items"][0]["text"], "new child");
    assert_eq!(s.forget_summary(0, 1).unwrap()["removed"], 2);
    assert_eq!(s.zoom(2, None).unwrap()["items"][0]["text"], "three");
}

#[test]
fn metric_and_lexical_recall_and_feedback() {
    let tmp = tempdir().unwrap();
    let db = tmp.path().join("test");
    for cfg in [
        StoreConfig::new(":memory:", "r"),
        StoreConfig::new(&db, "r"),
    ] {
        let mut s = Store::open(cfg).unwrap();
        for t in ["red fox", "fox red", "lake", "red fox"] {
            s.note(&note(t)).unwrap();
        }
        assert_eq!(
            s.recall("red fox", 1, 3000, "lexical", false).unwrap()["matches"][0]["text"],
            "red fox"
        );
        assert_eq!(
            s.recall("fox", 2, 3000, "auto", false).unwrap()["retrieval"]["selection"]["backend"],
            "cold_start"
        );
        let scan = s.recall("red fox", 4, 6000, "metric", false).unwrap();
        assert_eq!(scan["matches"][0]["id"], 1);
        assert_eq!(scan["matches"][1]["id"], 4);
        assert_eq!(s.consolidate(2, 0, 2).unwrap()["published"], true);
        let indexed = s.recall("red fox", 4, 6000, "metric", false).unwrap();
        assert_eq!(indexed["matches"], scan["matches"]);
        assert_eq!(indexed["retrieval"]["index_status"], "fresh");
        if let Some(p) = s.path() {
            let leaf: String = s
                .raw_conn()
                .query_row("SELECT sidecar_relpath FROM snapshots", [], |r| r.get(0))
                .unwrap();
            let sidecar = p.with_extension("sidecars").join(leaf);
            let mut bad = std::fs::read(&sidecar).unwrap();
            let last = bad.len() - 1;
            bad[last] ^= 1;
            std::fs::write(&sidecar, bad).unwrap();
        } else {
            s.raw_conn()
                .execute("UPDATE snapshots SET data=x'00'", [])
                .unwrap();
        }
        let fallback = s.recall("red fox", 4, 6000, "metric", false).unwrap();
        assert_eq!(fallback["matches"], scan["matches"]);
        assert_ne!(fallback["retrieval"]["index_status"], "fresh");
        assert_eq!(
            s.learn_recall("red fox", 0, "seen", 4, 6000, false)
                .unwrap()["duplicate"],
            false
        );
        assert_eq!(
            s.learn_recall("red fox", 0, "seen", 4, 6000, false)
                .unwrap()["duplicate"],
            true
        );
        let wake = s.wake(6000, Some("red fox")).unwrap();
        assert_eq!(wake["query_selection"]["backend"], "rust");
        assert_eq!(wake["query_selection"]["mode"], "hybrid");
        assert_eq!(wake["allocation"]["sequences"], json!([0]));
    }
}

#[test]
fn model_locations_replay_and_batch_limit() {
    let tmp = tempdir().unwrap();
    for mode in [RegisterPromotionMode::Auto, RegisterPromotionMode::Off] {
        let mut cfg = StoreConfig::new(tmp.path().join(format!("{mode:?}")), "models");
        cfg.register_promotion = mode;
        let mut s = Store::open(cfg.clone()).unwrap();
        s.model_create("port", "register", &spec()).unwrap();
        assert_eq!(s.model_advance("port", 0, &json!(1)).unwrap()["version"], 1);
        drop(s);
        let mut s = Store::open(cfg).unwrap();
        assert_eq!(
            s.model_advance("port", 0, &json!(1)).unwrap()["duplicate"],
            true
        );
        let too_many = vec![json!(0); 100001];
        assert!(s.model_advance_batch("port", 1, &too_many).is_err());
        assert_eq!(s.model_read("port", None).unwrap()["version"], 1);
        assert_eq!(
            s.model_advance_batch("port", 1, &too_many[..100000])
                .unwrap()["version"],
            100001
        );
        assert_eq!(s.model_list(1, "").unwrap()["models"][0]["version"], 100001);
    }
}

fn contract() -> Value {
    serde_json::from_str(include_str!("fixtures/contract.json")).unwrap()
}
fn manifest(root: &std::path::Path) -> Value {
    serde_json::from_slice(&std::fs::read(root.join("manifest.json")).unwrap()).unwrap()
}

#[test]
fn persistent_model_families_survive_coordinated_restore() {
    use taskmem::service::backup::{backup, restore};
    let tmp = tempdir().unwrap();
    let db = tmp.path().join("models");
    let mut store = Store::open(StoreConfig::new(&db, "scope")).unwrap();
    assert!(
        store
            .model_create("other", "six_state", &json!({}))
            .is_err()
    );
    let old = json!({"initial":0,"transitions":[[0,0]],"outputs":[null]});
    let candidate = json!({"initial":0,"transitions":[[0,1],[0,1]],"outputs":["pass","review"]});
    let machine = json!({"alphabet":["clean","found"],"old":old,"candidates":[candidate]});
    store.model_create("checks", "machine", &machine).unwrap();
    store.model_advance("checks", 0, &json!("found")).unwrap();
    store
        .model_create("signal", "temporal", &json!({"kind":"window","width":2}))
        .unwrap();
    store
        .model_advance_batch("signal", 0, &[json!(2), json!(3)])
        .unwrap();
    let bundle = tmp.path().join("bundle");
    let hash = backup(&db, &bundle).unwrap();
    let dest = tmp.path().join("restored");
    restore(&bundle, &dest, hash["manifest_sha256"].as_str().unwrap()).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        for dir in [&bundle, &dest] {
            assert_eq!(dir.metadata().unwrap().permissions().mode() & 0o077, 0);
        }
    }
    let mut restored = Store::open_existing(dest.join("taskmem.sqlite3"), "scope").unwrap();
    for (name, query) in [("checks", Some(json!(0))), ("signal", None)] {
        assert_eq!(
            restored.model_read(name, query.as_ref()).unwrap(),
            store.model_read(name, query.as_ref()).unwrap()
        );
    }
    assert_eq!(
        restored
            .model_advance("checks", 0, &json!("found"))
            .unwrap()["duplicate"],
        true
    );
    assert_eq!(
        restored
            .model_advance_batch("signal", 0, &[json!(2), json!(3)])
            .unwrap()["duplicate"],
        true
    );
}

#[test]
fn backup_and_restore_compare_authoritative_model_captures() {
    use taskmem::features::digest::sha256_hex;
    use taskmem::service::backup::{backup, restore};
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let db = root.join("live");
    let a = root.join("A");
    let b = root.join("B");
    assert_eq!(
        backup(&root.join("absent/missing"), &a).unwrap_err().class,
        ErrorClass::NotFound
    );
    assert!(!a.exists() && !root.join("absent").exists());
    let mut s = Store::open(StoreConfig::new(&db, "default")).unwrap();
    let mut anchor = note("configuration evidence");
    anchor.idempotency_key = Some("backup-anchor".into());
    s.note(&anchor).unwrap();
    s.model_create("port", "register", &spec()).unwrap();
    s.model_advance("port", 0, &json!(1)).unwrap();
    let ra = backup(&db, &a).unwrap();
    s.model_advance("port", 1, &json!(0)).unwrap();
    let rb = backup(&db, &b).unwrap();
    drop(s);
    let ma = manifest(&a);
    let mut mb = manifest(&b);
    assert_eq!(ma["source_export_sha256"], mb["source_export_sha256"]);
    for (receipt, input, ver) in [(ra, &a, 1), (rb, &b, 2)] {
        let hash = receipt["manifest_sha256"].as_str().unwrap();
        let dir = root.join(format!("restored-{ver}"));
        let m = manifest(input);
        assert_eq!(m["models"][0]["version"], ver);
        let retry = if ver == 1 {
            "463f2998327eb3a694145e60"
        } else {
            "5aaf1e183f1faf12c327dc2f"
        };
        if cfg!(unix) {
            assert_eq!(m["models"][0]["state"]["last_request_prefix"], retry)
        }
        let restored = restore(input, &dir, hash).unwrap();
        assert_eq!(restored["manifest_sha256"], hash);
        assert!(restore(input, &dir, hash).is_err());
        let mut s = Store::open_existing(dir.join("taskmem.sqlite3"), "default").unwrap();
        let answer = s.model_read("port", Some(&json!(0))).unwrap();
        assert_eq!(answer["version"], ver);
        assert_eq!(
            answer["answer"]["value"],
            json!({"numerator":if ver==1{7}else{1},"denominator":8})
        );
        assert_eq!(
            s.model_advance("port", ver - 1, &json!(if ver == 1 { 1 } else { 0 }))
                .unwrap()["duplicate"],
            true
        );
    }
    if cfg!(unix) {
        let entry = mb["files"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|v| v["path"].as_str().unwrap().ends_with(".tmreg"))
            .unwrap();
        let name = entry["path"].as_str().unwrap();
        let bytes = std::fs::read(a.join(name)).unwrap();
        std::fs::write(b.join(name), &bytes).unwrap();
        entry["sha256"] = sha256_hex(&bytes).into();
        let raw = serde_json::to_vec(&mb).unwrap();
        std::fs::write(b.join("manifest.json"), &raw).unwrap();
        let dest = root.join("mixed");
        let err = restore(&b, &dest, &sha256_hex(&raw)).unwrap_err();
        assert!(err.message.contains("active model projection"), "{err}");
        assert!(!dest.exists());
    }
}

#[test]
fn backup_memory_keeps_sql_retry_on_restore_and_promotion() {
    use taskmem::service::backup::{backup_memory, restore};
    let tmp = tempdir().unwrap();
    let bundle = tmp.path().join("mem");
    let target = tmp.path().join("restored");
    let mut s = Store::open_memory("default").unwrap();
    s.fact("key", "val", None).unwrap();
    s.model_create("port", "register", &spec()).unwrap();
    s.model_advance("port", 0, &json!(1)).unwrap();
    let receipt = backup_memory(&mut s, &bundle).unwrap();
    let m = manifest(&bundle);
    assert_eq!(
        m["models"][0]["state"]["last_request"],
        "463f2998327eb3a694145e6014444480b2235be84aa6cfd57871cc64f1cd816c"
    );
    restore(
        &bundle,
        &target,
        receipt["manifest_sha256"].as_str().unwrap(),
    )
    .unwrap();
    let mut restored = Store::open_existing(target.join("taskmem.sqlite3"), "default").unwrap();
    assert_eq!(s.export().unwrap(), restored.export().unwrap());
    assert_eq!(
        restored.model_read("port", Some(&json!(0))).unwrap()["answer"]["value"],
        json!({"numerator":7,"denominator":8})
    );
    assert_eq!(
        restored.model_advance("port", 0, &json!(1)).unwrap()["duplicate"],
        true
    );
    let empty = tmp.path().join("empty");
    let mut unrelated = Store::open_memory("default").unwrap();
    backup_memory(&mut unrelated, &empty).unwrap();
    assert_ne!(
        m["source_export_sha256"],
        manifest(&empty)["source_export_sha256"]
    );
}

#[test]
fn admitted_effect_replay_two_materializers() {
    use taskmem::features::digest::hex_lower;
    use taskmem::service::effects::{BatchV1, CheckpointV1};
    let tmp = tempdir().unwrap();
    let fixture = &contract()["admitted_effect_replay"];
    let cp: CheckpointV1 = serde_json::from_value(fixture["checkpoint"].clone()).unwrap();
    let raw = fixture["batches"].as_array().unwrap();
    let batches: Vec<BatchV1> = raw
        .iter()
        .cloned()
        .map(|v| serde_json::from_value(v).unwrap())
        .collect();
    let mut finals = vec![];
    for replica in fixture["replicas"].as_array().unwrap() {
        let db = tmp.path().join(replica["name"].as_str().unwrap());
        let mut cfg = StoreConfig::new(&db, "project");
        if replica["name"] == "A" {
            cfg.register_promotion = RegisterPromotionMode::Off;
        }
        let clock: fn() -> f64 = if replica["name"] == "A" {
            || 100.0
        } else {
            || 200.0
        };
        assert_eq!(Some(clock()), replica["wall_clock"].as_f64());
        let mut s = Store::open_with_clock(cfg.clone(), clock).unwrap();
        s.install_checkpoint_v1(&cp).unwrap();
        let unrelated = {
            let mut u = Store::open_with_clock(StoreConfig::new(&db, "other"), clock).unwrap();
            for _ in 18..replica["local_allocator_high_water"].as_i64().unwrap() {
                let mut n = note("unrelated");
                n.event_time = replica["wall_clock"].as_number().cloned();
                u.note(&n).unwrap();
            }
            u.export().unwrap()
        };
        assert_eq!(
            s.raw_conn()
                .query_row(
                    "SELECT seq FROM sqlite_sequence WHERE name='events'",
                    [],
                    |r| r.get::<_, i64>(0)
                )
                .unwrap(),
            replica["local_allocator_high_water"].as_i64().unwrap()
        );
        drop(s);
        let replay_clock = || panic!("effect replay read the admission clock");
        let mut s = Store::open_with_clock(cfg.clone(), replay_clock).unwrap();
        let mut prev = vec![];
        let mut receipts = vec![];
        for (i, b) in batches.iter().enumerate() {
            let expected = &fixture["expectations"][i];
            if i == 1 {
                assert!(s.apply_effect_v1(&batches[2]).is_err());
                assert_eq!(s.effect_cursor().unwrap().unwrap()["position"], 42);
            }
            assert_eq!(
                serde_json::to_value(s.apply_effect_v1(b).unwrap()).unwrap(),
                raw[i]["receipt"]
            );
            receipts.push(raw[i]["receipt"].clone());
            if i == 1 {
                assert_eq!(
                    serde_json::to_value(s.apply_effect_v1(b).unwrap()).unwrap(),
                    raw[i]["receipt"]
                );
                let mut changed = b.clone();
                changed.receipt.fingerprint = "0".repeat(64);
                assert!(s.apply_effect_v1(&changed).is_err());
                assert_eq!(prev, s.export().unwrap())
            }
            let lookup = s.lookup(&["build".into()], 1, None).unwrap();
            assert_eq!(lookup["revision"], expected["evidence_revision"]);
            assert_eq!(lookup["answer"]["build"], expected["lookup"]);
            assert_eq!(lookup["evidence"][0]["source_id"], 27);
            let cursor = s.effect_cursor().unwrap().unwrap();
            assert_eq!(cursor["position"], expected["position"]);
            let model = s.effect_model("port").unwrap();
            let expected_model = if i == 0 {
                &fixture["checkpoint"]["model"]
            } else {
                &raw[1]["state"]
            };
            for key in ["payload_hex", "bits", "version", "last_request"] {
                assert_eq!(model[key], expected_model[key]);
            }
            let read = s.model_read("port", Some(&json!(0))).unwrap();
            let value = &read["answer"]["value"];
            assert_eq!(
                format!("{}/{}", value["numerator"], value["denominator"]),
                expected["query_age_0"]
            );
            for r in &receipts {
                assert_eq!(
                    serde_json::to_value(
                        s.operation_receipt(r["operation_id"].as_str().unwrap())
                            .unwrap()
                            .unwrap()
                    )
                    .unwrap(),
                    *r
                )
            }
            if let Some(hex) = expected["citation_utf8_hex"].as_str() {
                let version = expected["source_version"].as_u64().unwrap();
                assert_eq!(
                    hex_lower(&s.expand_citation(27, version, 0, 11).unwrap()),
                    hex
                )
            }
            prev = s.export().unwrap();
            assert_eq!(prev[1]["created_at"].as_f64(), Some(12345.));
            assert_eq!(prev[1]["event_time"].as_f64(), Some(12345.));
            if i == 0 {
                drop(s);
                s = Store::open_with_clock(cfg.clone(), replay_clock).unwrap()
            }
        }
        drop(s);
        let mut s = Store::open(cfg).unwrap();
        assert_eq!(
            s.lookup(&["build".into()], 1, Some(0)).unwrap()["answer"]["build"],
            "make"
        );
        assert_eq!(
            s.lookup(&["build".into()], 1, Some(1)).unwrap_err().message,
            fixture["expectations"][2]["pin_1_error"].as_str().unwrap()
        );
        assert!(s.expand_citation(27, 1, 0, 11).is_err());
        finals.push(s.export().unwrap());
        assert_eq!(
            Store::open_existing(&db, "other")
                .unwrap()
                .export()
                .unwrap(),
            unrelated
        );
    }
    assert_eq!(finals[0], finals[1]);
}

#[test]
fn skills_share_portable_ownership_and_protect_edits() {
    use taskmem::skills;
    let tmp = tempdir().unwrap();
    let root = tmp.path().canonicalize().unwrap();
    std::fs::create_dir(root.join(".git")).unwrap();
    let sub = root.join("sub");
    std::fs::create_dir(&sub).unwrap();
    let dest = root.join(".agents/skills/taskmem");
    assert_eq!(
        skills::install("codex", "project", &sub, true).unwrap()["destination"],
        dest.to_str().unwrap()
    );
    assert!(!root.join(".agents").exists());
    assert_eq!(
        skills::install("codex", "project", &sub, false).unwrap()["changed"],
        true
    );
    assert_eq!(
        skills::install("agents", "project", &sub, false).unwrap()["changed"],
        false
    );
    assert_eq!(
        skills::status("agents", "project", &sub).unwrap()["status"],
        "installed"
    );
    std::fs::write(dest.join("SKILL.md"), "custom").unwrap();
    assert!(skills::install("codex", "project", &root, false).is_err());
    assert!(skills::uninstall("agents", "project", &root, false).is_err());
    assert_eq!(
        std::fs::read_to_string(dest.join("SKILL.md")).unwrap(),
        "custom"
    );
    std::fs::write(dest.join("SKILL.md"), skills::SKILL).unwrap();
    assert_eq!(
        skills::uninstall("agents", "project", &root, true).unwrap()["changed"],
        true
    );
    assert!(dest.exists());
    skills::uninstall("agents", "project", &root, false).unwrap();
    assert!(!dest.exists());
    assert_eq!(
        skills::status("claude", "project", &root).unwrap()["destination"],
        root.join(".claude/skills/taskmem").to_str().unwrap()
    );
}

#[test]
fn usage_readonly_and_legacy_vector_compaction() {
    let tmp = tempdir().unwrap();
    let db = tmp.path().join("store");
    let mut s = Store::open(StoreConfig::new(&db, "ns")).unwrap();
    let mut n = note("ordinary");
    n.tags.push("auto".into());
    assert_eq!(s.note(&n).unwrap()["id"], 1);
    assert_eq!(s.note(&n).unwrap()["id"], 2);
    s.record_read("wake", 2, Some("repo")).unwrap();
    s.record_read("recall", 0, None).unwrap();
    let usage = s.usage().unwrap();
    assert_eq!(usage["namespaces"][0]["reads"]["empty"], 1);
    assert_eq!(usage["namespaces"][0]["auto_sources"], 2);
    assert_eq!(s.stats().unwrap()["reads"]["by_tool"]["wake"]["total"], 1);
    n.tags = vec!["AUTO".into()];
    s.note(&n).unwrap();
    assert_eq!(s.stats().unwrap()["auto_sources"], 2);
    assert_eq!(s.compact_vectors(true).unwrap()["converted"], 0);
    drop(s);
    let mut s = Store::open_read_only(db, "ns").unwrap();
    assert_eq!(s.export().unwrap().len(), 3);
    assert!(s.fact("k", "v", None).is_err());
}

#[test]
fn backup_rejects_malformed_manifests_and_nonregular_inputs_before_publication() {
    use taskmem::{
        features::digest::sha256_hex,
        service::backup::{backup, restore},
    };
    let tmp = tempdir().unwrap();
    let db = tmp.path().join("empty");
    let bundle = tmp.path().join("bundle");
    drop(Store::open(StoreConfig::new(&db, "default")).unwrap());
    let r = backup(&db, &bundle).unwrap();
    let original = std::fs::read(bundle.join("manifest.json")).unwrap();
    let expected = r["manifest_sha256"].as_str().unwrap();
    let dest = tmp.path().join("restored");
    assert!(restore(&bundle, &dest, &"0".repeat(64)).is_err());
    assert!(restore(&bundle, &bundle.join("nested"), expected).is_err());
    let sides = tmp.path().join("empty.sidecars");
    std::fs::create_dir(&sides).unwrap();
    assert!(backup(&db, &sides.join("bad")).is_err());
    assert!(!sides.join("bad").exists());
    let m = manifest(&bundle);
    assert_eq!(m["source_events"], 0);
    assert_eq!(m["source_export_sha256"], sha256_hex(&[]));
    let mut wrong = m.clone();
    wrong["version"] = 2.into();
    let mut escape = m.clone();
    escape["files"][0]["path"] = "../other".into();
    let mut extra = m.clone();
    extra["extra"] = true.into();
    let mut dup = m.clone();
    dup["files"]
        .as_array_mut()
        .unwrap()
        .push(m["files"][0].clone());
    let duplicate_key = String::from_utf8(original.clone()).unwrap().replacen(
        "\"version\":1",
        "\"version\":0,\"version\":1",
        1,
    );
    for altered in [
        wrong.to_string(),
        escape.to_string(),
        extra.to_string(),
        dup.to_string(),
        duplicate_key,
    ] {
        std::fs::write(bundle.join("manifest.json"), &altered).unwrap();
        assert!(restore(&bundle, &dest, &sha256_hex(altered.as_bytes())).is_err());
        assert!(!dest.exists());
    }
    std::fs::write(bundle.join("manifest.json"), original).unwrap();
    std::fs::write(bundle.join("extra"), "extra").unwrap();
    assert!(restore(&bundle, &dest, expected).is_err());
    std::fs::remove_file(bundle.join("extra")).unwrap();
    #[cfg(unix)]
    {
        let external = tmp.path().join("external");
        std::fs::rename(bundle.join("taskmem.sqlite3"), &external).unwrap();
        std::os::unix::fs::symlink(&external, bundle.join("taskmem.sqlite3")).unwrap();
        assert!(restore(&bundle, &dest, expected).is_err());
        assert!(!dest.exists());
        std::fs::remove_file(bundle.join("taskmem.sqlite3")).unwrap();
        std::fs::rename(&external, bundle.join("taskmem.sqlite3")).unwrap();
    }
    assert!(restore(&bundle, &dest, expected).is_ok());
}

#[test]
fn metric_winners_are_selected_before_any_source_body_is_hydrated() {
    let mut s = Store::open_memory("scope").unwrap();
    assert_eq!(s.consolidate(8, 0, 1).unwrap()["source_count"], 0);
    assert_eq!(
        s.recall("needle", 1, 6000, "metric", false).unwrap()["matches"],
        json!([])
    );
    s.note(&note("needle")).unwrap();
    s.note(&note("unrelated")).unwrap();
    // Supply a legacy override so exhaustive distance evaluation needs no source
    // decoding for this deliberately unreadable losing body.
    let vector = taskmem::features::vector::embed("unrelated", 128).unwrap();
    s.raw_conn()
        .execute(
            "INSERT INTO event_vector_overrides VALUES(2,?)",
            [taskmem::features::vector::encode_vector_le(&vector)],
        )
        .unwrap();
    // The losing event cannot be hydrated as a UTF-8 String.
    s.raw_conn()
        .execute("UPDATE events SET text=x'ff' WHERE id=2", [])
        .unwrap();
    for indexed in [false, true] {
        if indexed {
            s.consolidate(2, 0, 2).unwrap();
        }
        let matches = s.recall("needle", 1, 6000, "metric", false).unwrap();
        assert_eq!(matches["matches"][0]["id"], 1);
    }
}

#[test]
fn readonly_model_handle_cannot_advance_an_existing_arena() {
    let tmp = tempdir().unwrap();
    let db = tmp.path().join("models");
    let mut writer = Store::open(StoreConfig::new(&db, "r")).unwrap();
    writer.model_create("a", "register", &spec()).unwrap();
    writer.model_advance("a", 0, &json!(1)).unwrap();
    drop(writer);
    let mut reader = Store::open_read_only(&db, "r").unwrap();
    assert!(reader.model_advance("a", 1, &json!(0)).is_err());
    assert!(reader.model_advance("a", 0, &json!(1)).is_err());
    assert_eq!(reader.model_read("a", None).unwrap()["version"], 1);
}

#[test]
fn replayed_redaction_revokes_source_versions_and_receipts_cannot_restore_bytes() {
    use taskmem::service::effects::{BatchV1, CheckpointV1};
    let f = &contract()["admitted_effect_replay"];
    let mut s = Store::open_memory("project").unwrap();
    let cp: CheckpointV1 = serde_json::from_value(f["checkpoint"].clone()).unwrap();
    s.install_checkpoint_v1(&cp).unwrap();
    let mut batches = vec![];
    for raw in f["batches"].as_array().unwrap() {
        let b: BatchV1 = serde_json::from_value(raw.clone()).unwrap();
        s.apply_effect_v1(&b).unwrap();
        batches.push(b);
    }
    let r = json!({"space":"project","lineage":"L","operation_id":"erase","fingerprint":"f".repeat(64),"position":45,"evidence_revision":3,"source_id":27});
    let erase:BatchV1=serde_json::from_value(json!({"position":45,"previous":44,"effect":"redact_source","id":27,"seq":1,"prior_source_version":2,"source_version":3,"invalidate_pins_including_seq":1,"receipt":r})).unwrap();
    s.apply_effect_v1(&erase).unwrap();
    assert_eq!(s.read_fact("build", 1000).unwrap()["status"], "absent");
    assert_eq!(
        s.lookup(&["build".into()], 1, Some(2)).unwrap_err().class,
        ErrorClass::StaleRevision
    );
    for version in 1..=3 {
        assert!(s.expand_citation(27, version, 0, 1).is_err())
    }
    assert_eq!(s.apply_effect_v1(&batches[0]).unwrap().operation_id, "P7");
    assert_eq!(s.export().unwrap()[1]["text"], "[redacted by user]");
    assert_eq!(
        s.fact("build", "cargo build", Some("P7"))
            .unwrap_err()
            .class,
        ErrorClass::Conflict
    );
}

#[test]
fn citation_requires_the_content_of_the_admitted_version() {
    use taskmem::service::effects::{BatchV1, CheckpointV1};
    let fixture = &contract()["admitted_effect_replay"];
    let mut store = Store::open_memory("project").unwrap();
    let checkpoint: CheckpointV1 = serde_json::from_value(fixture["checkpoint"].clone()).unwrap();
    store.install_checkpoint_v1(&checkpoint).unwrap();
    let batches: Vec<BatchV1> = serde_json::from_value(fixture["batches"].clone()).unwrap();
    store.apply_effect_v1(&batches[0]).unwrap();
    store.apply_effect_v1(&batches[1]).unwrap();
    assert!(store.expand_citation(27, 1, 0, 1).is_ok());
    store.revise(1, "locally edited").unwrap();
    assert_eq!(
        store.expand_citation(27, 1, 0, 1).unwrap_err().class,
        ErrorClass::Conflict
    );
    assert_eq!(
        store.apply_effect_v1(&batches[2]).unwrap_err().class,
        ErrorClass::Conflict
    );
    assert_eq!(store.effect_cursor().unwrap().unwrap()["position"], 43);
}

#[test]
fn hybrid_ranking_honors_phrase_pin_timestamp_and_encoder_similarity() {
    use taskmem::{
        features::{
            unicode::UnicodeVersion,
            vector::{embed_for_version, version_for_fingerprint},
        },
        math::metric::hybrid_sum_for_version,
    };
    let mut s =
        Store::open_with_clock(StoreConfig::new(":memory:", "rank"), || 8_640_000.).unwrap();
    let mut older = note("fox red");
    older.event_time = Some(0.into());
    s.note(&older).unwrap();
    let newer = s.note(&note("fox red")).unwrap();
    let mut pinned = note("fox red");
    pinned.pin = true;
    s.note(&pinned).unwrap();
    let phrase = s.note(&note("red fox")).unwrap();
    let lexical = s.recall("red fox", 4, 5000, "lexical", false).unwrap();
    let hybrid = s.recall("red fox", 4, 5000, "hybrid", false).unwrap();
    assert_eq!(lexical["matches"][0]["id"], phrase["id"]);
    assert_eq!(lexical["matches"][1]["id"], 3);
    assert_eq!(lexical["matches"][2]["id"], newer["id"]);
    let encoder =
        version_for_fingerprint(128, hybrid["retrieval"]["feature_space"].as_str().unwrap())
            .unwrap();
    assert_eq!(encoder, UnicodeVersion::DEFAULT);
    let a = embed_for_version("red fox", 128, encoder).unwrap();
    for m in hybrid["matches"].as_array().unwrap() {
        let l = lexical["matches"]
            .as_array()
            .unwrap()
            .iter()
            .find(|l| l["id"] == m["id"])
            .unwrap();
        let b = embed_for_version(l["text"].as_str().unwrap(), 128, encoder).unwrap();
        let similarity = hybrid_sum_for_version(&a, &b, encoder).unwrap().max(0.);
        assert!(
            (m["score"].as_f64().unwrap() - l["score"].as_f64().unwrap() - 0.6 * similarity).abs()
                < 1e-14
        );
    }
    assert_eq!(
        s.recall("fox", 4, 5000, "bm25", false).unwrap()["matches"]
            .as_array()
            .unwrap()
            .len(),
        4
    );
    let limited = s.recall("red fox", 4, 2, "hybrid", false).unwrap();
    assert_eq!(limited["chars"], 2);
    assert_eq!(limited["matches"], json!([]));
    s.learn_recall("red fox", 3, "positive", 4, 5000, false)
        .unwrap();
    s.learn_recall("red fox", 2, "partial", 4, 2, false)
        .unwrap();
    let wake = s
        .wake_with_demand(5000, Some("fox"), "1/2", "previous_source")
        .unwrap();
    let select = &wake["query_selection"];
    assert_eq!(select["observations"], 2);
    assert_eq!(select["mean_next_age"], "4/3");
    assert_eq!(select["effective_observations"], "9/5");
    assert_eq!(select["demand_context"], "unconditional_backoff");
}

#[test]
fn multi_namespace_backup_includes_every_arena_and_no_derived_files() {
    use taskmem::service::backup::{backup, restore};
    let tmp = tempdir().unwrap();
    let db = tmp.path().join("shared");
    for ns in ["z-namespace", "a-namespace"] {
        let mut s = Store::open(StoreConfig::new(&db, ns)).unwrap();
        s.fact("same", "old", None).unwrap();
        s.fact("same", ns, None).unwrap();
        s.note(&note("erased")).unwrap();
        s.redact(2).unwrap();
        s.model_create("port", "register", &spec()).unwrap();
        s.model_advance("port", 0, &json!(1)).unwrap();
        s.consolidate(2, 0, 1).unwrap();
    }
    let bundle = tmp.path().join("bundle");
    let receipt = backup(&db, &bundle).unwrap();
    let m = manifest(&bundle);
    assert_eq!(m["source_events"], 6);
    assert_eq!(m["models"][0]["namespace"], "a-namespace");
    assert_eq!(m["models"][1]["namespace"], "z-namespace");
    assert_eq!(
        m["files"].as_array().unwrap().len(),
        if cfg!(unix) { 3 } else { 1 }
    );
    let target = tmp.path().join("restored");
    restore(
        &bundle,
        &target,
        receipt["manifest_sha256"].as_str().unwrap(),
    )
    .unwrap();
    #[cfg(unix)]
    for root in [&bundle, &target] {
        use std::os::unix::fs::PermissionsExt;
        for entry in m["files"].as_array().unwrap() {
            let permissions = std::fs::metadata(root.join(entry["path"].as_str().unwrap()))
                .unwrap()
                .permissions();
            assert_eq!(permissions.mode() & 0o777, 0o600);
        }
    }
    for ns in ["z-namespace", "a-namespace"] {
        let mut s = Store::open_existing(target.join("taskmem.sqlite3"), ns).unwrap();
        assert_eq!(s.read_fact("same", 100).unwrap()["text"], ns);
        assert_eq!(
            s.model_advance("port", 0, &json!(1)).unwrap()["duplicate"],
            true
        );
        assert_eq!(s.export().unwrap()[2]["kind"], "redacted");
        assert_eq!(
            s.recall(ns, 1, 1000, "metric", false).unwrap()["matches"][0]["seq"],
            1
        );
    }
}

#[test]
fn logical_archive_preserves_history_feedback_and_authoritative_models() {
    let dir = tempdir().unwrap();
    let src = dir.path().join("source");
    let archive = dir.path().join("cold.gz");
    let mut s = Store::open(StoreConfig::new(&src, "first")).unwrap();
    let old_id = s.fact("key", "old", Some("a")).unwrap()["id"]
        .as_i64()
        .unwrap();
    s.fact("key", "new", Some("b")).unwrap();
    let mut custom = vec![0.0; 128];
    custom[0] = -0.0;
    custom[1] = f64::from_bits(1);
    custom[2] = 0.25;
    let custom_bytes = taskmem::features::vector::encode_vector_le(&custom);
    s.raw_conn()
        .execute(
            "INSERT INTO event_vector_overrides(event_id,vector) VALUES(?,?)",
            rusqlite::params![old_id, custom_bytes],
        )
        .unwrap();
    let history = s.recall("old", 2, 2000, "metric", true).unwrap()["matches"].clone();
    s.learn_recall("new", 1, "observation", 1, 1000, false)
        .unwrap();
    s.record_read("wake", 1, None).unwrap();
    s.record_read("recall", 1, None).unwrap();
    s.consolidate(1, 1, 1).unwrap();
    let expected = s.export().unwrap();
    let mut models = Store::open_existing(&src, "models-only").unwrap();
    models.model_create("m", "register", &spec()).unwrap();
    models.model_advance("m", 0, &json!(1)).unwrap();
    assert!(
        s.usage().unwrap()["namespaces"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v["namespace"] == "models-only" && v["sources"] == 0)
    );
    let digest = s.export_archive(&archive).unwrap()["sha256"].clone();
    s.raw_conn()
        .execute_batch(
            "CREATE TEMP TABLE saved_counts AS SELECT * FROM read_counts;
        DELETE FROM read_counts;
        INSERT INTO read_counts SELECT * FROM saved_counts ORDER BY tool;
        DROP TABLE saved_counts;",
        )
        .unwrap();
    let reordered = dir.path().join("reordered.gz");
    assert_eq!(s.export_archive(&reordered).unwrap()["sha256"], digest);
    assert_eq!(
        std::fs::read(&reordered).unwrap(),
        std::fs::read(&archive).unwrap()
    );
    let dest = dir.path().join("restored");
    let mut r = Store::open(StoreConfig::new(&dest, "first")).unwrap();
    assert_eq!(r.import_archive(&archive).unwrap()["sha256"], digest);
    assert!(r.import_archive(&archive).is_err());
    assert_eq!(r.export().unwrap(), expected);
    let restored_override: Vec<u8> = r
        .raw_conn()
        .query_row(
            "SELECT vector FROM event_vector_overrides WHERE event_id=?",
            [old_id],
            |row| row.get(0),
        )
        .unwrap();
    assert_eq!(restored_override, custom_bytes);
    assert_eq!(
        r.recall("old", 2, 2000, "metric", true).unwrap()["matches"],
        history
    );
    assert_eq!(r.stats().unwrap()["index_status"], "absent");
    assert!(
        r.learn_recall("new", 1, "observation", 1, 1000, false)
            .unwrap()["duplicate"]
            == true
    );
    let mut other = Store::open_existing(&dest, "models-only").unwrap();
    assert_eq!(
        other.model_read("m", None).unwrap(),
        models.model_read("m", None).unwrap()
    );
    assert_eq!(
        other.model_advance("m", 0, &json!(1)).unwrap()["duplicate"],
        true
    );
    let mut envelope: Value = serde_json::from_reader(flate2::read::GzDecoder::new(
        std::fs::File::open(&archive).unwrap(),
    ))
    .unwrap();
    envelope["archive"]["tables"]["events"][0][3] = "altered source".into();
    let mut compressed = flate2::write::GzEncoder::new(
        std::fs::File::create(&archive).unwrap(),
        flate2::Compression::best(),
    );
    serde_json::to_writer(&mut compressed, &envelope).unwrap();
    compressed.finish().unwrap();
    let empty = Store::open_memory("empty").unwrap();
    assert!(
        empty
            .import_archive(&archive)
            .unwrap_err()
            .message
            .contains("checksum mismatch")
    );
    assert_eq!(empty.stats().unwrap()["source_count"], 0);
}

#[test]
fn gc_and_purge_scope_index_generations_and_fts() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("db");
    let mut a = Store::open(StoreConfig::new(&db, "a")).unwrap();
    let mut b = Store::open_existing(&db, "b").unwrap();
    a.note(&note("shared")).unwrap();
    b.note(&note("shared")).unwrap();
    a.consolidate(1, 0, 1).unwrap();
    b.consolidate(1, 0, 1).unwrap();
    let sidecars = dir.path().join("db.sidecars");
    let count = || {
        std::fs::read_dir(&sidecars)
            .unwrap()
            .filter(|e| {
                e.as_ref()
                    .unwrap()
                    .path()
                    .extension()
                    .is_some_and(|s| s == "tmidx")
            })
            .count()
    };
    assert_eq!(count(), 2);
    a.note(&note("new generation")).unwrap();
    a.consolidate(1, 0, 1).unwrap();
    assert_eq!(count(), 2);
    let arena = sidecars.join("separate.tmreg");
    std::fs::write(&arena, b"register bytes").unwrap();
    let prefix = taskmem::features::digest::sha256_hex(b"a");
    let alias = sidecars.join(format!("{}.v0.{}.tmidx", &prefix[..16], "0".repeat(64)));
    std::fs::hard_link(&arena, &alias).unwrap();
    a.gc_sidecars("a").unwrap();
    assert!(!alias.exists());
    assert_eq!(std::fs::read(&arena).unwrap(), b"register bytes");
    for (owner, conversation) in [
        ("a", "shared-profile"),
        ("\0taskmem/materializer/v1", "a"),
        ("\0taskmem/materializer/v1", "b"),
    ] {
        a.raw_conn().execute("INSERT INTO profile_turns(owner,conversation,turn_id,request_hash) VALUES(?,?,'one','digest')",[owner,conversation]).unwrap();
    }
    assert_eq!(a.purge_namespace("a").unwrap()["sidecar_gc_complete"], true);
    assert_eq!(
        a.raw_conn()
            .query_row("SELECT count(*) FROM profile_turns", [], |r| r
                .get::<_, u32>(0))
            .unwrap(),
        2
    );
    assert_eq!(
        a.raw_conn()
            .query_row(
                "SELECT count(*) FROM profile_turns WHERE owner=? AND conversation='a'",
                ["\0taskmem/materializer/v1"],
                |r| r.get::<_, u32>(0)
            )
            .unwrap(),
        0
    );
    assert_eq!(count(), 1);
    assert_eq!(
        b.recall("shared", 1, 1000, "bm25", false).unwrap()["matches"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(
        a.recall("shared", 1, 1000, "bm25", false).unwrap()["matches"],
        json!([])
    );
    b.model_create("register", "register", &spec()).unwrap();
    if taskmem::platform::locks::arena_supported() {
        assert!(b.purge_namespace("b").is_err());
    }
}

#[test]
fn demotion_applies_only_to_heuristic_modes_and_preserves_metric_ties() {
    let mut s = Store::open_memory("n").unwrap();
    let mut auto = note("exact term");
    auto.tags.push("auto".into());
    s.note(&auto).unwrap();
    s.note(&note("exact term")).unwrap();
    for mode in ["lexical", "hybrid"] {
        let hits = s.recall("exact term", 2, 1000, mode, false).unwrap();
        assert_eq!(hits["matches"][0]["id"], 2);
        assert!(
            hits["matches"][1]["score"].as_f64().unwrap()
                < 0.56 * hits["matches"][0]["score"].as_f64().unwrap()
        );
    }
    for mode in ["bm25", "metric"] {
        assert_eq!(
            s.recall("exact term", 2, 1000, mode, false).unwrap()["matches"][0]["id"],
            1
        );
    }
    assert!(s.wake(20, None).unwrap()["budget_warning"].is_string());
}

#[test]
fn document_cache_keeps_alternating_namespaces_and_history_views() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("shared");
    for namespace in ["a", "b"] {
        let mut writer = Store::open(StoreConfig::new(&path, namespace)).unwrap();
        writer.note(&note(namespace)).unwrap();
    }
    // Keep this database's RecallCache alive across reopen checks so parallel tests
    // opening other temp databases cannot evict it from the process-wide 4-slot pool.
    let _keep_alive = Store::open_read_only(&path, "a").unwrap();
    for (namespace, history, hit) in [
        ("a", false, false),
        ("b", false, false),
        ("a", true, false),
        ("a", false, true),
        ("b", false, true),
    ] {
        let reader = Store::open_read_only(&path, namespace).unwrap();
        let result = reader
            .recall(namespace, 1, 500, "lexical", history)
            .unwrap();
        assert_eq!(result["matches"][0]["text"], namespace);
        assert_eq!(result["retrieval"]["document_cache_hit"], hit);
    }
}

#[test]
fn reopened_reader_reuses_exact_results_and_tracks_edits() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("cache");
    let mut writer = Store::open(StoreConfig::new(&db, "cache")).unwrap();
    writer.note(&note("original")).unwrap();
    let reader = Store::open_read_only(&db, "cache").unwrap();
    let first = reader.recall("original", 1, 1000, "metric", false).unwrap();
    assert_eq!(first["retrieval"]["query_cache_hit"], false);
    let reopened = Store::open_read_only(&db, "cache").unwrap();
    let repeated = reopened
        .recall("original", 1, 1000, "metric", false)
        .unwrap();
    assert_eq!(repeated["matches"], first["matches"]);
    assert_eq!(repeated["retrieval"]["query_cache_hit"], true);
    assert_eq!(
        reopened
            .recall("original", 1, 1000, "lexical", false)
            .unwrap()["matches"][0]["text"],
        "original"
    );
    writer.revise(0, "replacement").unwrap();
    let edited = reopened
        .recall("original", 1, 1000, "metric", false)
        .unwrap();
    assert_eq!(edited["retrieval"]["query_cache_hit"], false);
    assert_eq!(edited["matches"][0]["text"], "replacement");
    assert_eq!(
        reopened
            .recall("original", 1, 1000, "lexical", false)
            .unwrap()["matches"],
        json!([])
    );
}

#[test]
fn wake_reserves_space_for_demand_query_and_history() {
    let mut store = Store::open_memory("priority").unwrap();
    let query = "quartz shipment";
    let evidence = store
        .note(&note("quartz shipment arrived Tuesday"))
        .unwrap();
    let recent = store.note(&note("pears are on the counter")).unwrap();
    let long = "é".repeat(3600);
    for i in 0..12 {
        store.fact(&format!("fixture.{i}"), &long, None).unwrap();
    }
    let pinned = store
        .note(&Note {
            pin: true,
            ..note(&long)
        })
        .unwrap();
    store
        .learn_recall(query, 0, "demand", 8, 8_000, false)
        .unwrap();

    for query in [Some(query), None] {
        let wake = store.wake(8000, query).unwrap();
        let items = wake["items"].as_array().unwrap();
        assert!(wake["allocation"]["available_chars"].as_u64().unwrap() >= 5200);
        assert_eq!(wake["allocation"]["sequences"], json!([evidence["seq"]]));
        assert!(items.iter().any(|item| item["seq"] == recent["seq"]));
        assert_eq!(items[0]["seq"], pinned["seq"]);
        assert_eq!(items[0]["excerpt_truncated"], true);
        assert_eq!(items[0]["text"].as_str().unwrap().chars().count(), 450);
        assert!(
            items
                .iter()
                .filter(|item| item["kind"] == "fact")
                .all(|item| { item["text"].as_str().unwrap().chars().count() <= 450 })
        );
        assert_eq!(wake["truncated"], true);
        assert!(wake["chars"].as_u64().unwrap() <= 8000);
    }
    let seq = pinned["seq"].as_i64().unwrap();
    assert_eq!(store.zoom(seq, None).unwrap()["items"][0]["text"], long);
}

#[test]
fn wake_keeps_priority_items_whole_when_they_fit() {
    let mut store = Store::open_memory("priority").unwrap();
    let long = "é".repeat(620);
    store
        .note(&Note {
            pin: true,
            ..note(&long)
        })
        .unwrap();
    store.fact("fixture", &long, None).unwrap();
    store.note(&note("query evidence here")).unwrap();
    let wake = store.wake(8000, Some("query evidence")).unwrap();
    for item in &wake["items"].as_array().unwrap()[..2] {
        assert_eq!(item["text"], long);
        assert_eq!(item["excerpt_truncated"], false);
    }
    let small = store.wake(499, Some("query evidence")).unwrap();
    assert_eq!(small["items"][0]["seq"], 0);
    assert_eq!(small["items"][0]["excerpt_truncated"], true);

    let mut only_fact = Store::open_memory("only_fact").unwrap();
    let text = "é".repeat(3500);
    only_fact.fact("fixture", &text, None).unwrap();
    let wake = only_fact.wake(8000, None).unwrap();
    assert_eq!(wake["items"][0]["text"], text);
    assert_eq!(wake["truncated"], false);
}

#[test]
fn zoom_reads_short_unaligned_ranges_and_preserves_tree_expansion() {
    let mut store = Store::open_memory("zoom").unwrap();
    for i in 0..20 {
        store.note(&note(&format!("source {i}"))).unwrap();
    }
    let range = store.zoom(1, Some(16)).unwrap();
    let items = range["items"].as_array().unwrap();
    assert_eq!(range["leaf"], false);
    assert_eq!(items.len(), 16);
    for (seq, item) in (1..=16).zip(items) {
        assert_eq!(item["seq"], seq);
        assert_eq!(item["type"], "source");
        assert_eq!(item["text"], format!("source {seq}"));
    }
    assert_eq!(
        store.zoom(7, Some(7)).unwrap(),
        store.zoom(7, None).unwrap()
    );
    assert_eq!(
        store.zoom(0, Some(7)).unwrap()["items"][0]["type"],
        "interval"
    );
    store.merge(0, 1, "first pair", None).unwrap();
    assert_eq!(
        store.zoom(0, Some(3)).unwrap()["items"][0]["text"],
        "first pair"
    );
    for (lo, hi) in [(-1, 2), (4, 3), (19, 20), (1, 17)] {
        assert!(
            store
                .zoom(lo, Some(hi))
                .unwrap_err()
                .message
                .contains("seq")
        );
    }
    assert!(
        store
            .merge(1, 3, "unaligned", None)
            .unwrap_err()
            .message
            .contains("dyadic")
    );
}

#[test]
fn recall_selection_needs_five_observations_that_carry_weight() {
    let mut store = Store::open_memory("selection").unwrap();
    let query = "red fox";
    store
        .note(&Note {
            pin: true,
            ..note(&format!(
                "red fox {}",
                "moons, nebulae, satellites. ".repeat(70)
            ))
        })
        .unwrap();
    store.note(&note("red fox")).unwrap();
    assert_eq!(
        store.recall(query, 1, 8000, "lexical", false).unwrap()["matches"][0]["seq"],
        0
    );
    assert_eq!(
        store.recall(query, 1, 8000, "hybrid", false).unwrap()["matches"][0]["seq"],
        1
    );
    for n in 1..=5 {
        let id = format!("sample-{n}");
        let receipt = store.learn_recall(query, 0, &id, 1, 8000, false).unwrap();
        let expected = if n < 5 { "hybrid" } else { "lexical" };
        let selection = &receipt["selection"];
        assert_eq!(selection["observations"], n);
        assert_eq!(selection["mode"], expected);
        assert_eq!(selection["empirical_miss_risk"]["hybrid"], "1");
        assert_eq!(
            store.wake(8000, Some(query)).unwrap()["query_selection"]["mode"],
            expected
        );
    }
    let conditional = store
        .wake_with_demand(8000, Some(query), "1", "previous_source")
        .unwrap();
    assert_eq!(conditional["query_selection"]["weighted_observations"], 4);
    assert_eq!(conditional["query_selection"]["mode"], "hybrid");
}

#[test]
fn wake_stops_after_filling_the_budget_and_tries_shorter_sources() {
    let mut store = Store::open_memory("stream").unwrap();
    store.note(&note("old")).unwrap();
    store.note(&note("x")).unwrap();
    let heading = store.wake(1000, None).unwrap()["text"]
        .as_str()
        .unwrap()
        .lines()
        .next()
        .unwrap()
        .chars()
        .count();
    let short_budget = heading + "\n[source #1 id=2 note CURRENT] x".chars().count();
    store.note(&note(&"long ".repeat(100))).unwrap();
    store
        .raw_conn()
        .execute("UPDATE events SET tags='invalid JSON' WHERE seq=0", [])
        .unwrap();
    let packed = store.wake(short_budget, None).unwrap();
    assert_eq!(packed["items"][0]["seq"], 1);
    assert_eq!(packed["chars"], short_budget);
    assert_eq!(packed["truncated"], true);
    let too_small = store.wake(heading + 30, None).unwrap();
    assert_eq!(too_small["items"], json!([]));
    assert!(too_small["budget_warning"].is_string());
}

#[test]
fn external_fts_tracks_edits_and_tombstones_without_duplicating_sources() {
    let mut store = Store::open_memory("fts").unwrap();
    store.note(&note("verbatim Oldword\n  spacing")).unwrap();
    let find =
        |s: &Store, term: &str| s.recall(term, 4, 2000, "bm25", false).unwrap()["matches"].clone();
    assert_eq!(
        find(&store, "Oldword")[0]["text"],
        "verbatim Oldword\n  spacing"
    );
    store.revise(0, "verbatim Newword\t spacing").unwrap();
    assert_eq!(find(&store, "Oldword"), json!([]));
    assert_eq!(
        find(&store, "Newword")[0]["text"],
        "verbatim Newword\t spacing"
    );
    store.redact(0).unwrap();
    assert_eq!(find(&store, "Newword"), json!([]));
    for query in [
        "SELECT count(*) FROM sqlite_schema WHERE name='event_fts_content'",
        "SELECT count(*) FROM pragma_table_info('events') WHERE name='vector'",
        "SELECT count(*) FROM event_vector_overrides",
    ] {
        assert_eq!(
            store
                .raw_conn()
                .query_row(query, [], |r| r.get::<_, i64>(0))
                .unwrap(),
            0
        );
    }
}

#[test]
fn wake_seeks_over_enclosed_leaves_and_prefers_the_widest_summary() {
    let mut store = Store::open_memory("interval").unwrap();
    for i in 0..16 {
        store.note(&note(&format!("source {i}"))).unwrap();
    }
    let db = store.raw_conn();
    db.execute(
        "INSERT INTO summaries SELECT id,0,7,'wide','d',0 FROM namespaces WHERE name='interval'",
        [],
    )
    .unwrap();
    db.execute(
        "INSERT INTO summaries SELECT id,4,7,'narrow','d',0 FROM namespaces WHERE name='interval'",
        [],
    )
    .unwrap();
    db.execute(
        "UPDATE events SET tags='invalid JSON' WHERE seq BETWEEN 0 AND 7",
        [],
    )
    .unwrap();
    let packet = store.wake(4096, None).unwrap();
    let items = packet["items"].as_array().unwrap();
    assert_eq!(items.len(), 9);
    for (item, seq) in items[..8].iter().zip((8..16).rev()) {
        assert_eq!(item["seq"], seq);
    }
    assert_eq!(items[8]["text"], "wide");
    assert_eq!(packet["truncated"], false);
}

mod metric_refresh {
    use super::*;
    use std::cell::{Cell, RefCell};
    use taskmem::service::{
        OpenMode,
        refresh::{RefreshOutcome, RefreshPolicy},
    };

    thread_local!(static NOW: Cell<f64> = const { Cell::new(1_000_000.) });
    fn clock() -> f64 {
        NOW.with(Cell::get)
    }
    fn advance(seconds: f64) {
        NOW.with(|now| now.set(now.get() + seconds));
    }
    fn open(db: &std::path::Path) -> Store {
        Store::open_with_clock(StoreConfig::new(db, "synthetic"), clock).unwrap()
    }
    fn write(s: &mut Store, n: usize) {
        for _ in 0..n {
            advance(1.);
            s.note(&note("synthetic refresh evidence")).unwrap();
        }
    }
    const POLICY: RefreshPolicy = RefreshPolicy {
        max_pending_changes: 32,
        max_dirty_seconds: 600.,
    };
    fn never() -> bool {
        false
    }

    #[test]
    fn change_threshold_and_dirty_age_govern_rebuilds() {
        let dir = tempdir().unwrap();
        let mut s = open(&dir.path().join("store.db"));
        assert!(!s.metric_refresh_due(&POLICY).unwrap(), "empty namespace");
        assert_eq!(
            s.refresh_metric_snapshot(&POLICY, &never).unwrap(),
            RefreshOutcome::NotDue
        );
        // A missing snapshot obeys the same thresholds as a stale one.
        write(&mut s, 31);
        assert!(!s.metric_refresh_due(&POLICY).unwrap());
        write(&mut s, 1);
        assert!(s.metric_refresh_due(&POLICY).unwrap());
        assert_eq!(
            s.refresh_metric_snapshot(&POLICY, &never).unwrap(),
            RefreshOutcome::Published {
                source_revision: 31
            }
        );
        assert_eq!(s.stats().unwrap()["index_status"], "fresh");
        let metric = s
            .recall("synthetic evidence", 4, 6000, "metric", false)
            .unwrap();
        assert_eq!(metric["retrieval"]["index_status"], "fresh");
        assert!(!s.metric_refresh_due(&POLICY).unwrap(), "fresh snapshot");

        // One more change waits for the dirty age, measured from the snapshot.
        write(&mut s, 1);
        assert_eq!(s.stats().unwrap()["index_status"], "stale");
        advance(598.);
        assert!(!s.metric_refresh_due(&POLICY).unwrap());
        advance(1.);
        assert!(s.metric_refresh_due(&POLICY).unwrap());
        assert_eq!(
            s.refresh_metric_snapshot(&POLICY, &never).unwrap(),
            RefreshOutcome::Published {
                source_revision: 32
            }
        );
        // Without new changes the snapshot never ages into a rebuild.
        advance(86_400.);
        assert!(!s.metric_refresh_due(&POLICY).unwrap());
    }

    #[test]
    fn a_small_namespace_without_snapshot_is_built_once_it_ages() {
        let dir = tempdir().unwrap();
        let mut s = open(&dir.path().join("store.db"));
        write(&mut s, 3);
        advance(597.);
        assert!(!s.metric_refresh_due(&POLICY).unwrap());
        advance(1.);
        assert!(s.metric_refresh_due(&POLICY).unwrap());
        s.refresh_metric_snapshot(&POLICY, &never).unwrap();
        assert_eq!(s.stats().unwrap()["index_status"], "fresh");
    }

    #[test]
    fn read_only_cancelled_and_superseded_builds_publish_nothing() {
        let dir = tempdir().unwrap();
        let db = dir.path().join("store.db");
        let mut s = open(&db);
        write(&mut s, 40);

        let mut config = StoreConfig::new(&db, "synthetic");
        config.mode = OpenMode::ReadOnlyExisting;
        let mut reader = Store::open_with_clock(config, clock).unwrap();
        assert!(reader.metric_refresh_due(&POLICY).unwrap());
        assert_eq!(
            reader.refresh_metric_snapshot(&POLICY, &never).unwrap(),
            RefreshOutcome::ReadOnly
        );

        let cancelled = s.refresh_metric_snapshot(&POLICY, &|| true).unwrap_err();
        assert_eq!(cancelled.class, ErrorClass::DeadlineExceeded);
        assert_eq!(s.stats().unwrap()["index_status"], "absent");

        // Another writer commits while the build trains without a transaction.
        let other = RefCell::new(open(&db));
        let concurrent = || {
            if other.borrow().stats().unwrap()["source_count"] == 40 {
                other
                    .borrow_mut()
                    .note(&note("synthetic concurrent write"))
                    .unwrap();
            }
            false
        };
        assert_eq!(
            s.refresh_metric_snapshot(&POLICY, &concurrent).unwrap(),
            RefreshOutcome::Superseded
        );
        assert_eq!(s.stats().unwrap()["index_status"], "absent");
        assert!(s.metric_refresh_due(&POLICY).unwrap());
        assert!(matches!(
            s.refresh_metric_snapshot(&POLICY, &never).unwrap(),
            RefreshOutcome::Published { .. }
        ));
    }
}

#[test]
fn embed_folded_matches_embed_bit_for_bit() {
    use taskmem::features::{
        unicode::{UnicodeVersion, normalize_nfkc_casefold_for_version},
        vector::{embed_folded_for_version, embed_for_version},
    };
    let samples = [
        "Deploy PR #1578 (74b3e63a0) to staging & production",
        "Straße ﬁle Café naïve_token 2026-12-21",
        "a ab a ab a_1 b_2",
        "   !!!   ",
    ];
    for sample in samples {
        let folded = normalize_nfkc_casefold_for_version(sample, UnicodeVersion::DEFAULT);
        let a = embed_for_version(sample, 128, UnicodeVersion::DEFAULT).unwrap();
        let b = embed_folded_for_version(&folded, 128, UnicodeVersion::DEFAULT).unwrap();
        assert_eq!(a.len(), b.len());
        for (x, y) in a.iter().zip(&b) {
            assert_eq!(x.to_bits(), y.to_bits(), "sample={sample}");
        }
    }
}

#[test]
fn hybrid_abstains_on_out_of_corpus_queries_and_preserves_vector_overrides() {
    use taskmem::features::vector::{embed, encode_vector_le};
    let mut s = Store::open_memory("abstain").unwrap();
    for i in 0..12 {
        s.note(&note(&format!(
            "Rust workspace clippy test verification commit {i}"
        )))
        .unwrap();
    }
    let out_of_corpus = s
        .recall(
            "antarctic penguin migration telemetry",
            5,
            4000,
            "hybrid",
            false,
        )
        .unwrap();
    assert_eq!(out_of_corpus["matches"], json!([]));

    // Explicit vector overrides remain searchable even with zero lexical overlap.
    let target = s
        .note(&note("opaque placeholder record without matching words"))
        .unwrap();
    let vec = embed("antarctic penguin migration telemetry", 128).unwrap();
    s.raw_conn()
        .execute(
            "INSERT INTO event_vector_overrides(event_id, vector) VALUES(?1, ?2)",
            rusqlite::params![target["id"].as_i64().unwrap(), encode_vector_le(&vec)],
        )
        .unwrap();
    let overridden = Store::open_memory("abstain_override").unwrap();
    drop(overridden);
    // Clear cache via revise-equivalent? Reopen or query fresh store with override before cache warm.
    let dir = tempdir().unwrap();
    let db = dir.path().join("override.db");
    let mut w = Store::open(StoreConfig::new(&db, "ov")).unwrap();
    let rec = w
        .note(&note("opaque placeholder record without matching words"))
        .unwrap();
    w.raw_conn()
        .execute(
            "INSERT INTO event_vector_overrides(event_id, vector) VALUES(?1, ?2)",
            rusqlite::params![rec["id"].as_i64().unwrap(), encode_vector_le(&vec)],
        )
        .unwrap();
    let r = Store::open_read_only(&db, "ov").unwrap();
    let hit = r
        .recall(
            "antarctic penguin migration telemetry",
            5,
            4000,
            "hybrid",
            false,
        )
        .unwrap();
    assert_eq!(hit["matches"][0]["seq"], rec["seq"]);
}

#[test]
fn wake_surfaces_summaries_even_with_large_unsummarized_tail() {
    let mut s = Store::open_memory("backlog").unwrap();
    for i in 0..40 {
        s.note(&note(&format!(
            "Synthetic decision {i}: {}",
            "detail ".repeat(45)
        )))
        .unwrap();
    }
    s.merge(0, 1, "Covered earliest pair summary", None)
        .unwrap();
    let wake = s.wake(4000, None).unwrap();
    let items = wake["items"].as_array().unwrap();
    assert!(
        items
            .iter()
            .any(|it| it["type"] == "summary" && it["lo"] == 0 && it["hi"] == 1),
        "expected wake to reserve space for older summaries: {items:?}"
    );
    assert!(
        items
            .iter()
            .any(|it| it["type"] == "source" && it["seq"] == 39),
        "expected wake to still include freshest leaf: {items:?}"
    );

    // Queried wake must also reserve space for covering summaries before ranked hits exhaust budget.
    let queried = s.wake(4000, Some("detail decision")).unwrap();
    let q_items = queried["items"].as_array().unwrap();
    assert!(
        q_items
            .iter()
            .any(|it| it["type"] == "summary" && it["lo"] == 0 && it["hi"] == 1),
        "expected queried wake with backlog to include covering summary: {q_items:?}"
    );
    assert!(
        q_items.iter().any(|it| it["score"].is_number()),
        "expected queried wake to still include ranked query hits: {q_items:?}"
    );

    // Even when summaries are caught up (end - hi == 8), queried wake still surfaces summaries.
    let mut caught_up = Store::open_memory("caught-up").unwrap();
    for i in 0..16 {
        caught_up
            .note(&note(&format!(
                "Synthetic alpha decision {i}: {}",
                "alpha ".repeat(80)
            )))
            .unwrap();
    }
    caught_up.merge(0, 1, "Summary 0-1", None).unwrap();
    caught_up.merge(2, 3, "Summary 2-3", None).unwrap();
    caught_up.merge(4, 5, "Summary 4-5", None).unwrap();
    caught_up.merge(6, 7, "Summary 6-7", None).unwrap();
    caught_up.merge(0, 3, "Summary 0-3", None).unwrap();
    caught_up.merge(4, 7, "Summary 4-7", None).unwrap();
    caught_up
        .merge(0, 7, "Covered full early history 0-7", None)
        .unwrap();
    let q_caught = caught_up.wake(4000, Some("alpha decision")).unwrap();
    let c_items = q_caught["items"].as_array().unwrap();
    assert!(
        c_items
            .iter()
            .any(|it| it["type"] == "summary" && it["lo"] == 0 && it["hi"] == 7),
        "expected queried wake on caught-up namespace to surface summary 0-7: {c_items:?}"
    );
}

#[test]
fn consolidate_heals_drifted_active_count_and_stats_detects_drift() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("drift.db");
    let mut s = Store::open(StoreConfig::new(&db, "drift")).unwrap();
    for i in 0..10 {
        s.note(&note(&format!("synthetic metric note {i}")))
            .unwrap();
    }
    s.consolidate(2, 0, 2).unwrap();
    assert_eq!(s.stats().unwrap()["index_status"], "fresh");
    assert_eq!(
        s.recall("metric note", 3, 2000, "metric", false).unwrap()["retrieval"]["index_status"],
        "fresh"
    );

    // Simulate legacy active_count drift (off by -2).
    s.raw_conn()
        .execute(
            "UPDATE namespace_state SET active_count = active_count - 2
             WHERE namespace_id=(SELECT id FROM namespaces WHERE name='drift')",
            [],
        )
        .unwrap();
    assert_eq!(s.stats().unwrap()["index_status"], "stale");
    assert_eq!(
        s.recall("metric note", 3, 2000, "metric", false).unwrap()["retrieval"]["index_status"],
        "stale: exhaustive fallback"
    );

    // Consolidate repairs active_count atomically and restores fresh metric index use.
    let published = s.consolidate(2, 0, 2).unwrap();
    assert_eq!(published["published"], true);
    assert_eq!(s.stats().unwrap()["index_status"], "fresh");
    assert_eq!(
        s.recall("metric note", 3, 2000, "metric", false).unwrap()["retrieval"]["index_status"],
        "fresh"
    );
}
