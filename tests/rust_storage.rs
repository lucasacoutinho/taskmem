use rusqlite::{Connection, params};
use std::{fs, path::Path};
use taskmem::domain::{
    Claim, ErrorClass, EventKind, ModelRecord, ReadBudget, RegisterPromotionMode, Revision,
};
use taskmem::storage::{
    arena, events, evidence,
    io::{
        filesystem::SidecarDir,
        sqlite::{self, OpenMode},
    },
    models,
};
use tempfile::tempdir;

fn contract() -> serde_json::Value {
    serde_json::from_str(include_str!("fixtures/contract.json")).unwrap()
}
fn memory() -> Connection {
    sqlite::open(Path::new(":memory:"), OpenMode::InMemory, "n").unwrap()
}
fn has_scanstatus(c: &Connection) -> bool {
    c.query_row(
        "SELECT sqlite_compileoption_used('ENABLE_STMT_SCANSTATUS')",
        [],
        |r| r.get(0),
    )
    .unwrap()
}
#[test]
fn linked_engine_and_connection_flags() {
    let c = memory();
    if has_scanstatus(&c) {
        assert!(
            sqlite::verify_compile_options(&c)
                .unwrap()
                .iter()
                .any(|x| x == "ENABLE_STMT_SCANSTATUS")
        );
    }
    for (name, want) in [
        ("foreign_keys", 1),
        ("secure_delete", 1),
        ("busy_timeout", 15000),
        ("trusted_schema", 0),
        ("cache_size", -2048),
    ] {
        assert_eq!(
            c.pragma_query_value(None, name, |r| r.get::<_, i64>(0))
                .unwrap(),
            want
        );
    }
}

fn fact(key: &str, text: &str, retry: Option<&str>) -> events::Note {
    events::Note {
        text: text.into(),
        kind: EventKind::Fact,
        key: Some(key.into()),
        source: Some("synthetic".into()),
        tags: vec![],
        pin: false,
        event_time: None,
        idempotency_key: retry.map(Into::into),
    }
}

#[test]
fn historical_schemas_preserve_export_and_allow_new_writes() {
    let taskmem_has_fact_edits = |c: &Connection| {
        c.query_row(
            "SELECT EXISTS(SELECT 1 FROM sqlite_schema WHERE name='fact_edits')",
            [],
            |r| r.get::<_, bool>(0),
        )
        .unwrap()
    };
    use taskmem::features::vector::encoder_fingerprint;
    let schemas: serde_json::Value =
        serde_json::from_str(include_str!("fixtures/schemas.json")).unwrap();
    let ns = schemas["namespace"].as_str().unwrap();
    let fixtures = schemas["fixtures"].as_array().unwrap();
    assert_eq!(
        fixtures
            .iter()
            .map(|f| f["version"].as_i64().unwrap())
            .collect::<Vec<_>>(),
        [0, 1, 1, 2, 3, 4, 5]
    );
    for f in fixtures {
        let dir = tempdir().unwrap();
        let path = dir.path().join("archive");
        let old = Connection::open(&path).unwrap();
        let mut ddl = f["objects_in_sort_order"]
            .as_array()
            .unwrap()
            .iter()
            .map(|id| &schemas["ddl_objects_by_id"][id.as_str().unwrap()])
            .collect::<Vec<_>>();
        ddl.sort_by_key(|o| match o[0].as_str().unwrap() {
            "table" => 0,
            "index" => 1,
            _ => 2,
        });
        for o in ddl {
            if !o[1].as_str().unwrap().starts_with("event_fts_") {
                old.execute_batch(o[2].as_str().unwrap()).unwrap();
            }
        }
        let v = f["version"].as_i64().unwrap();
        let rows = f["post_migration_export"].as_array().unwrap();
        if v == 5 {
            old.pragma_update(None, "application_id", 0x544D454D)
                .unwrap();
            old.pragma_update(None, "user_version", 5).unwrap();
            old.execute("INSERT INTO namespaces(id,name) VALUES(1,?)", [ns])
                .unwrap();
            for r in rows {
                old.execute("INSERT INTO events(id,namespace_id,seq,text,kind,fact_key,source,tags,pinned,event_time,created_at,supersedes,request_hash,feature_version) VALUES(?,1,?,?,?,?,?,?,?,?,?,?,'fixture',?)",
                   params![r["id"].as_i64(),r["seq"].as_i64(),r["text"].as_str(),r["kind"].as_str(),r["key"].as_str(),r["source"].as_str(),r["tags"].to_string(),r["pin"].as_bool(),r["event_time"].as_f64(),r["created_at"].as_f64(),r["supersedes"].as_i64(),encoder_fingerprint(128).unwrap()]).unwrap();
                if r["active"] == true {
                    old.execute(
                        "INSERT INTO facts VALUES(1,?,?)",
                        params![r["key"].as_str(), r["id"].as_i64()],
                    )
                    .unwrap();
                }
            }
            old.execute(
                "INSERT INTO event_fts(rowid,text) SELECT id,text FROM events",
                [],
            )
            .unwrap();
            old.execute("INSERT INTO namespace_state VALUES(1,1,1,'fixture',1)", [])
                .unwrap();
        } else if v != 0 {
            old.pragma_update(None, "application_id", 0x544D454D)
                .unwrap();
            old.pragma_update(None, "user_version", v).unwrap();
            for row in rows {
                let vector = if v < 3 {
                    rusqlite::types::Value::Text(serde_json::to_string(&vec![0.; 128]).unwrap())
                } else {
                    rusqlite::types::Value::Blob(vec![0; 1024])
                };
                old.execute("INSERT INTO events(id,namespace,seq,text,kind,fact_key,source,tags,pinned,event_time,created_at,supersedes,request_hash,vector,feature_version) VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)",params![row["id"].as_i64(),ns,row["seq"].as_i64(),row["text"].as_str(),row["kind"].as_str(),row["key"].as_str(),row["source"].as_str(),row["tags"].to_string(),row["pin"].as_bool(),row["event_time"].as_f64(),row["created_at"].as_f64(),row["supersedes"].as_i64(),"fixture",vector,encoder_fingerprint(128).unwrap()]).unwrap();
                old.execute(
                    "INSERT INTO event_fts(rowid,text,namespace) VALUES(?,?,?)",
                    params![row["id"].as_i64(), row["text"].as_str(), ns],
                )
                .unwrap();
                if row["active"] == true {
                    old.execute(
                        "INSERT INTO facts VALUES(?,?,?)",
                        params![ns, row["key"].as_str(), row["id"].as_i64()],
                    )
                    .unwrap();
                }
            }
            if v >= 3 {
                old.execute(
                    "INSERT INTO namespace_state VALUES(?,1,1,'fixture',1)",
                    [ns],
                )
                .unwrap();
            }
        }
        if [2, 4].contains(&v) {
            if taskmem_has_fact_edits(&old) {
                old.execute("INSERT INTO fact_edits(namespace,revision,edit_count,source_seq) VALUES(?,2,1,0)", [ns]).unwrap();
            }
            old.execute(
                "INSERT INTO summaries VALUES(?,0,1,'preserved','digest',0)",
                [ns],
            )
            .unwrap();
            old.execute(
                "INSERT INTO recall_feedback_v1 VALUES(1,?,'obs','hash',1,0,1,0)",
                [ns],
            )
            .unwrap();
            old.execute("INSERT INTO finite_models(namespace,name,family,spec_hash,config,bits,payload,version) VALUES(?,'r','register','s','{}',8,x'04',4)",[ns]).unwrap();
            old.execute("INSERT INTO snapshots(namespace,revision,feature_version,data,created_at) VALUES(?,1,'old','archive',0)",[ns]).unwrap();
        }
        if v == 4 {
            let natural = taskmem::features::vector::embed("one", 128).unwrap();
            old.execute(
                "UPDATE events SET vector=? WHERE id=1",
                [taskmem::features::vector::encode_vector_le(&natural)],
            )
            .unwrap();
        }
        let historical_edits: i64 = if taskmem_has_fact_edits(&old) {
            old.query_row("SELECT count(*) FROM fact_edits", [], |r| r.get(0))
                .unwrap()
        } else {
            0
        };
        drop(old);
        let before = fs::read(&path).unwrap();
        if v == 4 {
            let bad_path = dir.path().join("bad-vector");
            fs::copy(&path, &bad_path).unwrap();
            let bad = Connection::open(&bad_path).unwrap();
            bad.execute("UPDATE events SET vector=x'12' WHERE id=2", [])
                .unwrap();
            drop(bad);
            let prior = fs::read(&bad_path).unwrap();
            assert!(sqlite::open(&bad_path, OpenMode::ReadWriteExisting, ns).is_err());
            assert_eq!(fs::read(&bad_path).unwrap(), prior);
        }
        let backup_dir = dir.path().join("backup");
        let backup = taskmem::service::backup::backup(&path, &backup_dir).unwrap();
        let manifest: serde_json::Value =
            serde_json::from_slice(&fs::read(backup_dir.join("manifest.json")).unwrap()).unwrap();
        assert_eq!(manifest["schema_version"], v);
        if [2, 4].contains(&v) {
            let restored = dir.path().join("restored");
            taskmem::service::backup::restore(
                &backup_dir,
                &restored,
                backup["manifest_sha256"].as_str().unwrap(),
            )
            .unwrap();
            let old_image = Connection::open_with_flags(
                restored.join("taskmem.sqlite3"),
                rusqlite::OpenFlags::SQLITE_OPEN_READ_ONLY,
            )
            .unwrap();
            assert_eq!(
                old_image
                    .pragma_query_value(None, "user_version", |r| r.get::<_, i64>(0))
                    .unwrap(),
                v
            );
            assert_eq!(
                old_image
                    .query_row("SELECT count(*) FROM events WHERE namespace=?", [ns], |r| r
                        .get::<_, usize>(0))
                    .unwrap(),
                rows.len()
            );
        }
        assert_eq!(before, fs::read(&path).unwrap());
        let mut c = sqlite::open(&path, OpenMode::ReadWriteExisting, ns).unwrap();
        if [2, 4].contains(&v) {
            assert_eq!(c.query_row("SELECT count(*) FROM fact_edits WHERE revision=2 AND edit_count=1 AND source_seq=0", [], |r| r.get::<_,i64>(0)).unwrap(), historical_edits);
            assert_eq!(events::summaries(&c, ns).unwrap()[0].text, "preserved");
            assert!(events::feedback(&c, ns, 1).unwrap()[0].lexical);
            assert_eq!(
                events::snapshot(&c, ns).unwrap().unwrap().data.unwrap(),
                b"archive"
            );
            assert_eq!(
                c.query_row("SELECT payload FROM finite_models", [], |r| r
                    .get::<_, Vec<u8>>(0))
                    .unwrap(),
                [4]
            );
            assert_eq!(
                c.query_row(
                    "SELECT count(*) FROM event_vector_overrides WHERE vector=zeroblob(1024)",
                    [],
                    |r| r.get::<_, i64>(0)
                )
                .unwrap(),
                if v == 4 { 1 } else { 2 }
            );
        }
        assert_eq!(
            c.pragma_query_value(None, "user_version", |r| r.get::<_, i32>(0))
                .unwrap(),
            5
        );
        let exported:Vec<_>=events::events(&c,ns).unwrap().into_iter().map(|e|{
            let active:bool=c.query_row("SELECT EXISTS(SELECT 1 FROM facts WHERE namespace_id=(SELECT id FROM namespaces WHERE name=?) AND event_id=?)",params![ns,e.id],|r|r.get(0)).unwrap();
            serde_json::json!({"id":e.id,"seq":e.seq,"text":e.text,"kind":e.kind,"key":e.fact_key,"source":e.source,"tags":e.tags,"pin":e.pinned,"created_at":e.created_at,"event_time":e.event_time,"supersedes":e.supersedes,"active":active})
        }).collect();
        assert_eq!(&exported, rows);
        if v == 5 {
            drop(c);
            assert_eq!(before, fs::read(&path).unwrap());
            c = sqlite::open(&path, OpenMode::ReadWriteExisting, ns).unwrap();
        }
        assert_eq!(
            events::admit(&mut c, ns, &fact("k", "next", None), 1.)
                .unwrap()
                .event
                .seq,
            rows.len() as i64
        );
        drop(c);
        sqlite::open(&path, OpenMode::ReadOnlyExisting, ns).unwrap();
    }
}
#[test]
fn no_create_and_refusal_preserve_closed_files() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("missing/subdir/database");
    for mode in [OpenMode::ReadOnlyExisting, OpenMode::ReadWriteExisting] {
        assert_eq!(
            sqlite::open(&path, mode, "n").unwrap_err().class,
            ErrorClass::NotFound
        );
        assert!(!dir.path().join("missing").exists());
    }
    for ddl in [
        "CREATE TRIGGER unexpected AFTER INSERT ON events BEGIN DELETE FROM facts; END",
        "DROP TRIGGER finite_models_arena_authority; CREATE TRIGGER finite_models_arena_authority AFTER INSERT ON events BEGIN DELETE FROM facts; END",
        "CREATE VIEW unexpected AS SELECT 1",
        "DROP TABLE snapshots; CREATE TABLE snapshots ( namespace TEXT PRIMARY KEY, revision INTEGER NOT NULL, feature_version TEXT NOT NULL, data TEXT NOT NULL, created_at REAL NOT NULL)",
        "PRAGMA application_id=123",
        "PRAGMA user_version=6",
        "UPDATE events SET feature_version='unknown'",
    ] {
        let d = tempdir().unwrap();
        let p = d.path().join("db");
        let mut c = sqlite::open(&p, OpenMode::ReadWriteCreate, "n").unwrap();
        events::admit(&mut c, "n", &fact("a", "x", None), 1.).unwrap();
        c.execute_batch(ddl).unwrap();
        drop(c);
        let before = fs::read(&p).unwrap();
        assert_eq!(
            sqlite::open(&p, OpenMode::ReadWriteExisting, "n")
                .unwrap_err()
                .class,
            ErrorClass::Schema
        );
        assert_eq!(before, fs::read(&p).unwrap());
    }
}
#[test]
fn admission_revision_edit_budget_and_measured_key_seek() {
    let mut c = memory();
    let first = fact("k", "one", Some("1"));
    let id = events::admit(&mut c, "n", &first, 1.).unwrap().event.id;
    assert!(events::admit(&mut c, "n", &first, 2.).unwrap().duplicate);
    assert!(events::admit(&mut c, "n", &fact("k", "wrong", Some("1")), 2.).is_err());
    let next = events::admit(&mut c, "n", &fact("k", "two", Some("2")), 2.).unwrap();
    assert_eq!(next.event.supersedes, Some(id));
    assert_eq!(events::namespace_state(&c, "n").unwrap().active_count, 1);
    for (rev, value) in [(Some(Revision(0)), "one"), (None, "two")] {
        let view = evidence::ReadView::open(&mut c, "n", rev).unwrap();
        let result = view
            .lookup(&["k".into(), "k".into(), "absent".into()], ReadBudget(1))
            .unwrap();
        assert_eq!(result.info.reads_used, 1);
        assert_eq!(result.evidence[0].value.as_deref(), Some(value));
        assert_eq!(result.answer, None);
        assert_eq!(result.unresolved_keys, ["absent"]);
        let claims = [
            Claim::Equals {
                key: "k".into(),
                equals: value.into(),
            },
            Claim::Exists {
                key: "k".into(),
                exists: true,
            },
        ];
        let verified = view.verify(&claims, ReadBudget(1)).unwrap();
        assert_eq!(verified.answer, Some(true));
        assert_eq!(verified.info.reads_used, 1);
    }
    if has_scanstatus(&c) {
        let status = sqlite::scanstatus(&c, evidence::CURRENT_FACT_SQL, params!["n", "k"]).unwrap();
        assert_eq!(status.len(), 3);
        assert!(status.iter().all(|s| s.visits == 1));
    }
    events::edit(&mut c, "n", 0, Some("revised")).unwrap();
    for pin in [0, 1] {
        assert!(
            matches!(evidence::ReadView::open(&mut c,"n",Some(Revision(pin))),Err(e) if e.class==ErrorClass::StaleRevision)
        );
    }
    assert!(events::admit(&mut c, "n", &first, 3.).is_err());
    events::edit(&mut c, "n", 1, None).unwrap();
    assert!(
        !evidence::ReadView::open(&mut c, "n", None)
            .unwrap()
            .probe("k")
            .unwrap()
            .exists
    );
    let mut backup = Connection::open_in_memory().unwrap();
    sqlite::online_backup(&c, &mut backup).unwrap();
    assert_eq!(events::events(&backup, "n").unwrap().len(), 2);
}

fn fixture_bytes(f: &serde_json::Value) -> Vec<u8> {
    // The checked-in contract encodes its frozen artifacts with RFC 4648 base64.
    let alphabet = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::new();
    let mut carry = 0u32;
    let mut bits = 0;
    for b in f["base64"]
        .as_str()
        .unwrap()
        .bytes()
        .take_while(|&b| b != b'=')
    {
        carry = (carry << 6) | alphabet.iter().position(|x| *x == b).unwrap() as u32;
        bits += 6;
        if bits >= 8 {
            bits -= 8;
            out.push((carry >> bits) as u8);
        }
    }
    assert_eq!(out.len() as u64, f["bytes"].as_u64().unwrap());
    assert_eq!(
        taskmem::features::digest::sha256_hex(&out),
        f["sha256"].as_str().unwrap()
    );
    out
}
fn model() -> ModelRecord {
    ModelRecord {
        namespace: "n".into(),
        name: "counter".into(),
        family: "register".into(),
        spec_hash: "fixture".into(),
        config: serde_json::json!({}),
        bits: 9,
        payload: vec![0, 0],
        version: 0,
        last_request: None,
        slot_index: None,
    }
}
#[test]
fn arena_binary_fixtures_crc_padding_and_generations() {
    let contract = contract();
    let raw = fixture_bytes(&contract["binary_fixtures"]["width_9_arena"]);
    let mut slot = arena::Slot {
        generation: 2,
        payload: vec![1, 1],
        receipt: [0xab; 12],
    };
    assert_eq!(arena::encode(9, &slot).unwrap()[..], raw[..64]);
    slot.generation = 5;
    slot.payload = vec![0, 1];
    slot.receipt = [0x11; 12];
    let left = arena::encode(9, &slot).unwrap();
    let selected = |right: [u8; 64]| arena::select(9, &[left, right].concat());
    assert_eq!(selected(left).unwrap().half, 0);
    for changed in [
        arena::Slot {
            payload: vec![0, 2],
            ..slot.clone()
        },
        arena::Slot {
            receipt: [0x22; 12],
            ..slot.clone()
        },
    ] {
        assert_eq!(
            selected(arena::encode(9, &changed).unwrap())
                .unwrap_err()
                .class,
            ErrorClass::Record
        );
    }
    let newer = arena::Slot {
        generation: 6,
        ..slot.clone()
    };
    assert_eq!(selected(arena::encode(9, &newer).unwrap()).unwrap().half, 1);
    let mut corrupt = left;
    corrupt[11] ^= 1;
    assert!(arena::decode(9, &corrupt).is_none());
    assert_eq!(selected(corrupt).unwrap().half, 0);
    for bits in [0u32, 1, 7, 8, 9, 255, 256] {
        let mut payload = vec![0xff; bits.div_ceil(8) as usize];
        if bits % 8 != 0 {
            payload[0] = (1u8 << (bits % 8)) - 1;
        }
        let slot = arena::Slot {
            generation: 9,
            payload,
            receipt: [9; 12],
        };
        let mut raw = arena::encode(bits, &slot).unwrap();
        assert_eq!(arena::decode(bits, &raw).unwrap(), slot);
        if bits < 256 {
            raw[16] |= 0x80;
            let crc = crc32c::crc32c(&raw[..60]);
            raw[60..].copy_from_slice(&crc.to_le_bytes());
            assert!(arena::decode(bits, &raw).is_none());
        }
    }
}
#[cfg(unix)]
#[test]
fn promotion_replay_protection_and_confined_sidecars() {
    use std::os::unix::fs::symlink;
    let dir = tempdir().unwrap();
    let path = dir.path().join("db");
    let file = dir.path().join("db.sidecars").join(arena::filename("n"));
    let mut c = sqlite::open(&path, OpenMode::ReadWriteCreate, "n").unwrap();
    models::create(&mut c, Some(&path), RegisterPromotionMode::Off, &model()).unwrap();
    assert!(!file.exists());
    models::promote(&mut c, &path, "n", "counter").unwrap();
    assert!(c.execute("UPDATE finite_models SET version=7", []).is_err());
    let before = fs::read(&file).unwrap();
    let request = "11".repeat(32);
    let result = arena::advance(&path, "n", 0, 9, 0, 2, &request, |_| Ok(vec![1, 1])).unwrap();
    assert!(!result.duplicate);
    let first = fs::read(&file).unwrap();
    assert_eq!(first[..64], before[..64]);
    assert_ne!(first[64..], before[64..]);
    drop(c);
    let c = sqlite::open(&path, OpenMode::ReadWriteExisting, "n").unwrap();
    assert_eq!(
        models::read(&c, Some(&path), "n", "counter")
            .unwrap()
            .version,
        2
    );
    assert!(
        arena::advance(&path, "n", 0, 9, 0, 2, &request, |_| panic!(
            "replayed transition"
        ))
        .unwrap()
        .duplicate
    );
    assert_eq!(first, fs::read(&file).unwrap());
    assert!(arena::advance(&path, "n", 0, 9, 0, 2, &"22".repeat(32), |_| panic!()).is_err());
    let outside = dir.path().join("outside");
    fs::rename(&file, &outside).unwrap();
    symlink(&outside, &file).unwrap();
    assert!(arena::read(&path, "n", 0, 9).is_err());
    assert!(arena::advance(&path, "n", 0, 9, 2, 1, &request, |_| panic!()).is_err());
    assert_eq!(fs::read(&outside).unwrap(), first);
    let root = file.parent().unwrap();
    let moved = dir.path().join("moved");
    fs::rename(root, &moved).unwrap();
    symlink(&moved, root).unwrap();
    assert!(SidecarDir::open(&path, true).is_err());
    assert!(arena::read(&path, "n", 0, 9).is_err());
}

use taskmem::storage::metric_index::{self as metric, Identity, Member, MetricIndex, View};
fn member(id: i64, v: Vec<f64>) -> Member {
    Member {
        id,
        seq: id - 1,
        created_at: 1700000000.,
        vector: v,
    }
}
fn view() -> View {
    View {
        decay_seconds: None,
        weight_scale_log: 0.,
    }
}
fn identity() -> Identity<'static> {
    Identity {
        revision: 0,
        state_version: 1,
        feature_version: "test-encoder",
    }
}
fn off(b: &[u8], i: usize) -> usize {
    u64::from_le_bytes(b[i..i + 8].try_into().unwrap()) as usize
}
fn witness(dim: usize) -> Vec<Vec<Member>> {
    let mut points = Vec::new();
    for (i, x) in [
        f64::from_bits(1.0f64.to_bits() + 2),
        -f64::from_bits(1.0f64.to_bits() + 3),
        7.,
        8.,
    ]
    .into_iter()
    .enumerate()
    {
        let mut v = vec![0.; dim];
        v[..2].fill(x);
        points.push(member(i as i64 + 1, v));
    }
    vec![points[..2].to_vec(), points[2..].to_vec()]
}
fn rehash(b: &mut [u8]) {
    use sha2::{Digest, Sha256};
    let footer = b.len() - 64;
    let digest = Sha256::digest(&b[..footer]);
    b[footer..footer + 32].copy_from_slice(&digest);
}
#[test]
fn frozen_index_bytes_and_legacy_rejection() {
    let fixtures = &contract()["binary_fixtures"];
    let expected = fixture_bytes(&fixtures["one_record_index_v2"]);
    let feature = fixtures["one_record_index_v2"]["generator"]["feature_version"]
        .as_str()
        .unwrap();
    let id = Identity {
        feature_version: feature,
        ..identity()
    };
    let mut v = vec![0.; 128];
    v[0] = 1.;
    let row = Member {
        seq: 0,
        ..member(7, v.clone())
    };
    let built = metric::build(128, &[vec![row]], &[view()], id, 1700000000.).unwrap();
    assert_eq!(built, expected);
    assert_eq!(
        MetricIndex::validate(built.clone(), Some(id))
            .unwrap()
            .search(&v, 1)
            .unwrap()
            .hits[0]
            .id,
        7
    );
    assert!(MetricIndex::validate(built, Some(identity())).is_err());
    assert!(
        MetricIndex::validate(fixture_bytes(&fixtures["three_record_index_v1"]), None).is_err()
    );
}
fn malformed(bytes: &[u8], case: &str) -> Vec<u8> {
    let mut b = bytes.to_vec();
    let x = off(&b, 104) as u64;
    match case {
        "centroids-cross-views" => b[104..112].copy_from_slice(&(x - 64).to_le_bytes()),
        "member-extent-overflow" => b[112..120].copy_from_slice(&(u64::MAX - 63).to_le_bytes()),
        "unaligned-vectors" => {
            let x = off(&b, 120) as u64;
            b[120..128].copy_from_slice(&(x + 1).to_le_bytes());
        }
        "member-range-end" => b[196..200].copy_from_slice(&3u32.to_le_bytes()),
        "view-product-overflow" => {
            for i in [32, 36, 40] {
                b[i..i + 4].copy_from_slice(&u32::MAX.to_le_bytes());
            }
        }
        "cross-cluster-ownership" => b[200..208].copy_from_slice(&1u64.to_le_bytes()),
        "view-member-overlap" => b[112..120].copy_from_slice(&(x + 64).to_le_bytes()),
        "geometry" => b[168..176].fill(0),
        other => panic!("missing case {other}"),
    }
    rehash(&mut b);
    b
}
#[test]
fn reader_rejects_all_offset_malformations_with_valid_digests() {
    let cases = &contract()["metric_offset_malformations"]["cases"];
    let base = metric::build(2, &witness(2), &[view()], identity(), 0.).unwrap();
    for case in cases.as_object().unwrap().keys() {
        let b = malformed(&base, case);
        assert!(MetricIndex::validate(b, None).is_err(), "{case}");
    }
}
#[test]
fn geometric_validation_and_exact_pruning() {
    for dim in [2, 128] {
        let groups = witness(dim);
        let bytes = metric::build(
            dim,
            &groups,
            &[
                view(),
                View {
                    decay_seconds: Some(30.),
                    weight_scale_log: -2.,
                },
            ],
            identity(),
            0.,
        )
        .unwrap();
        let radius_bits = u64::from_le_bytes(bytes[168..176].try_into().unwrap());
        assert_eq!(radius_bits, 0x3ff6a09e667f3bd1);
        for bad in [0, 0x3ff6a09e667f3bd0u64] {
            let mut b = bytes.clone();
            b[168..176].copy_from_slice(&bad.to_le_bytes());
            rehash(&mut b);
            assert!(
                MetricIndex::validate(b, None)
                    .unwrap_err()
                    .message
                    .contains("does not enclose")
            );
        }
        let index = MetricIndex::validate(bytes, Some(identity())).unwrap();
        assert_eq!(index.geometry_checks(), 4);
        let mut pruned = false;
        for x in [1., -1., 0., 3.9, 7., 7.5, 8.] {
            let mut query = vec![0.; dim];
            query[..2].fill(x);
            let mut all: Vec<_> = groups
                .iter()
                .flatten()
                .map(|m| metric::Hit {
                    id: m.id,
                    distance: taskmem::math::metric::euclidean_distance(&query, &m.vector).unwrap(),
                })
                .collect();
            all.sort();
            for k in [0, 1, 2, 4, 8] {
                let got = index.search(&query, k).unwrap();
                assert_eq!(&got.hits, &all[..k.min(4)]);
                if x == 3.9 && k == 1 {
                    assert_eq!(got.hits[0].id, 1);
                    assert_eq!(got.hits[0].distance.to_bits(), 0x401067a60a4f71c0);
                }
                pruned |= k > 0 && got.searched_groups < 2;
            }
        }
        assert!(pruned);
    }
    let groups = vec![vec![member(10, vec![-1.])], vec![member(2, vec![1.])]];
    let bytes = metric::build(1, &groups, &[view()], identity(), 0.).unwrap();
    assert_eq!(
        MetricIndex::validate(bytes, None)
            .unwrap()
            .search(&[0.], 1)
            .unwrap()
            .hits[0]
            .id,
        2
    );
}
#[test]
fn layout_cardinality_boundaries() {
    for n in [0usize, 1, 63, 64, 65, 128, 129] {
        let g: Vec<_> = (0..n)
            .map(|i| member((1i64 << 52) + i as i64, vec![1., 1.]))
            .collect();
        let groups = if n == 0 { vec![] } else { vec![g] };
        let b = metric::build(2, &groups, &[view()], identity(), 1.).unwrap();
        let handle = MetricIndex::validate(b, Some(identity())).unwrap();
        let hits = handle.search(&[0., 0.], n + 1).unwrap().hits;
        assert_eq!(hits.len(), n);
        assert!(hits.windows(2).all(|p| p[0].id < p[1].id));
    }
}
#[test]
fn publish_inline_and_file_generations_and_exhaustive_fallback() {
    let dir = tempdir().unwrap();
    let db = dir.path().join("db");
    for path in [None, Some(db.as_path())] {
        let mut c = match path {
            Some(p) => sqlite::open(p, OpenMode::ReadWriteCreate, "n").unwrap(),
            None => memory(),
        };
        let feature = taskmem::features::vector::encoder_fingerprint(128).unwrap();
        let mut groups = witness(128);
        for m in groups.iter_mut().flatten() {
            let e = events::admit(
                &mut c,
                "n",
                &fact(&format!("k{}", m.id), "source", None),
                0.,
            )
            .unwrap();
            m.id = e.event.id;
            c.execute(
                "INSERT INTO event_vector_overrides(vector,event_id) VALUES(?,?)",
                params![taskmem::features::vector::encode_vector_le(&m.vector), m.id],
            )
            .unwrap();
        }
        let query = groups[0][0].vector.clone();
        let search = |c: &mut Connection| {
            let tx = c.transaction().unwrap();
            metric::search_store(&tx, path, "n", &feature, &query, 2, false).unwrap()
        };
        let baseline = search(&mut c);
        assert!(!baseline.indexed);
        let s = events::namespace_state(&c, "n").unwrap();
        let id = Identity {
            revision: s.revision,
            state_version: s.state_version as u64,
            feature_version: &feature,
        };
        let bytes = metric::build(128, &groups, &[view()], id, 0.).unwrap();
        let metadata = events::Snapshot {
            namespace: "n".into(),
            revision: s.revision,
            state_version: s.state_version,
            state_digest: s.state_digest,
            feature_version: feature.clone(),
            format_version: 2,
            sidecar_relpath: None,
            file_bytes: 0,
            file_sha256: String::new(),
            summary_json: "{}".into(),
            data: None,
            created_at: 0.,
        };
        metric::publish(&mut c, path, metadata.clone(), bytes.clone()).unwrap();
        let indexed = search(&mut c);
        assert!(indexed.indexed);
        assert_eq!(indexed.hits, baseline.hits);
        let manifest = contract();
        let cases = manifest["metric_offset_malformations"]["cases"]
            .as_object()
            .unwrap();
        for case in cases.keys().map(String::as_str).chain(["geometry"]) {
            let corrupt = malformed(&bytes, case);
            let digest = taskmem::features::digest::sha256_hex(&corrupt);
            if let Some(db) = path {
                let row = events::snapshot(&c, "n").unwrap().unwrap();
                let dir = SidecarDir::open(db, false).unwrap();
                dir.stage(row.sidecar_relpath.as_deref().unwrap(), &corrupt)
                    .unwrap()
                    .publish()
                    .unwrap();
                c.execute("UPDATE snapshots SET file_sha256=?", [digest])
                    .unwrap();
            } else {
                c.execute(
                    "UPDATE snapshots SET data=?,file_sha256=?",
                    params![corrupt, digest],
                )
                .unwrap();
            }
            let fallback = search(&mut c);
            assert!(!fallback.indexed);
            assert_eq!(baseline.hits, fallback.hits, "{case}");
        }
        events::admit(&mut c, "n", &fact("changed", "new", None), 1.).unwrap();
        assert_eq!(
            metric::publish(&mut c, path, metadata, bytes)
                .unwrap_err()
                .class,
            ErrorClass::StaleRevision
        );
    }
}

#[cfg(all(unix, feature = "failpoints"))]
#[test]
fn arena_faults_at_each_phase_and_each_write_prefix() {
    use arena::{Phase::*, failpoints};
    use std::{cell::RefCell, io, rc::Rc};
    let d = tempdir().unwrap();
    let db = d.path().join("db");
    let mut c = sqlite::open(&db, OpenMode::ReadWriteCreate, "n").unwrap();
    models::create(&mut c, Some(&db), RegisterPromotionMode::Auto, &model()).unwrap();
    drop(c);
    let file = d.path().join("db.sidecars").join(arena::filename("n"));
    let s = |g: u64| arena::Slot {
        generation: g,
        payload: vec![0, g as u8],
        receipt: [g as u8; 12],
    };
    for half in [0, 1] {
        let mut base = [0; 128];
        let active = half * 64;
        let other = (1 - half) * 64;
        base[active..active + 64].copy_from_slice(&arena::encode(9, &s(2)).unwrap());
        base[other..other + 64].copy_from_slice(&arena::encode(9, &s(1)).unwrap());
        for replay in [false, true] {
            let expected = if replay { 1 } else { 2 };
            let request = if replay { "02" } else { "03" }.repeat(32);
            let run = || {
                arena::advance(&db, "n", 0, 9, expected, 1, &request, |_| {
                    assert!(!replay);
                    Ok(s(3).payload)
                })
            };
            let phases = if replay {
                vec![ProtectionWrite, ProtectionSync]
            } else {
                vec![
                    ProtectionWrite,
                    ProtectionSync,
                    SuccessorWrite,
                    SuccessorSync,
                ]
            };
            for &phase in &phases {
                let is_write = matches!(phase, ProtectionWrite | SuccessorWrite);
                for prefix in 0..=if is_write { 64 } else { 0 } {
                    fs::write(&file, base).unwrap();
                    let calls = Rc::new(RefCell::new(Vec::new()));
                    let seen = calls.clone();
                    let mut written = 0;
                    let mut fail_next_sync = false;
                    failpoints::install(Some(Box::new(move |p, off, n| {
                        seen.borrow_mut().push((p, off, n));
                        if p == phase {
                            if !is_write || written == prefix {
                                return Err(io::Error::from_raw_os_error(5));
                            }
                            let take = n.min(prefix - written).min(7);
                            written += take;
                            fail_next_sync = written == 64;
                            return Ok(take);
                        }
                        if fail_next_sync {
                            return Err(io::Error::from_raw_os_error(5));
                        }
                        Ok(n)
                    })));
                    let err = run().unwrap_err();
                    failpoints::install(None);
                    assert_eq!(err.class, ErrorClass::Io);
                    let bytes = fs::read(&file).unwrap();
                    let selected = arena::select(9, &bytes).unwrap();
                    assert!(selected.slot.generation >= 2);
                    if matches!(phase, ProtectionWrite | ProtectionSync) {
                        assert_eq!(bytes, base);
                        assert!(
                            !calls
                                .borrow()
                                .iter()
                                .any(|(p, _, _)| matches!(p, SuccessorSync | SuccessorWrite))
                        );
                    } else {
                        assert_eq!(bytes[active..active + 64], base[active..active + 64]);
                    }
                    assert_eq!(run().unwrap().slot.generation, if replay { 2 } else { 3 });
                }
            }
            fs::write(&file, base).unwrap();
            let log = Rc::new(RefCell::new(Vec::new()));
            let capture = log.clone();
            failpoints::install(Some(Box::new(move |p, o, n| {
                capture.borrow_mut().push((p, o, n));
                Ok(n)
            })));
            assert_eq!(run().unwrap().duplicate, replay);
            failpoints::install(None);
            assert_eq!(
                *log.borrow(),
                phases
                    .into_iter()
                    .map(|p| (
                        p,
                        if matches!(p, ProtectionWrite | ProtectionSync) {
                            active as u64
                        } else {
                            other as u64
                        },
                        if matches!(p, ProtectionWrite | SuccessorWrite) {
                            64
                        } else {
                            0
                        }
                    ))
                    .collect::<Vec<_>>()
            );
            fs::write(&file, base).unwrap();
            failpoints::install(Some(Box::new(|_, _, _| Ok(0))));
            assert_eq!(run().unwrap_err().class, ErrorClass::Io);
            failpoints::install(None);
            assert_eq!(base.as_slice(), fs::read(&file).unwrap());
        }
    }
}
#[test]
fn temporal_view_bytes_match_reference_writer() {
    let groups = vec![
        vec![
            Member {
                created_at: 8.,
                ..member(5, vec![1., -1.])
            },
            Member {
                created_at: 80.,
                ..member(1, vec![0.75, 2.])
            },
        ],
        vec![
            Member {
                created_at: -5.,
                ..member(22, vec![8., 7.])
            },
            Member {
                created_at: 49.,
                ..member(2, vec![8.1, 7.])
            },
        ],
    ];
    let b = metric::build(
        2,
        &groups,
        &[
            view(),
            View {
                decay_seconds: Some(6.),
                weight_scale_log: -2.,
            },
        ],
        identity(),
        50.,
    )
    .unwrap();
    // Golden digest from taskmem.sidecar_index.build_tmidx on the inputs above.
    assert_eq!(b.len(), 960);
    assert_eq!(
        taskmem::features::digest::sha256_hex(&b),
        "dd942015c7f9a5e7cea054ec4462d99a263ca13a1b8bf3aeccf5a3b3875d92fd"
    );
}
#[test]
fn sql_metadata_and_derived_invalidation() {
    let mut c = memory();
    let ns = "n";
    events::admit(&mut c, ns, &fact("k", "one", None), 1.).unwrap();
    let tx = c.transaction().unwrap();
    let s = events::Summary {
        namespace: ns.into(),
        lo: 0,
        hi: 1,
        text: "summary".into(),
        source_digest: "digest".into(),
        updated_at: 1.,
    };
    events::put_summary(&tx, &s).unwrap();
    let feedback = events::Feedback {
        namespace: ns.into(),
        observation_key: "obs".into(),
        request_hash: "digest".into(),
        target_seq: Some(0),
        hybrid: true,
        lexical: false,
        metric: true,
    };
    assert!(events::record_feedback(&tx, &feedback).unwrap());
    assert!(!events::record_feedback(&tx, &feedback).unwrap());
    let turn = events::ProfileTurn {
        owner: "o".into(),
        conversation: "c".into(),
        turn_id: "t".into(),
        request_hash: "digest".into(),
        events: Some("[]".into()),
        pending: None,
    };
    assert!(events::record_turn(&tx, &turn).unwrap());
    assert!(!events::record_turn(&tx, &turn).unwrap());
    let thread = events::AttachedThread {
        thread: "t".into(),
        workspace: "w".into(),
        granularity: Some("passages".into()),
    };
    events::attach(&tx, ns, &thread).unwrap();
    let check = events::TaskCheck {
        thread: "t".into(),
        item: "i".into(),
        digest: "d".into(),
        progress: "ok".into(),
        blocker: None,
        next_check: None,
    };
    assert!(events::put_check(&tx, ns, &check).unwrap());
    assert!(!events::put_check(&tx, ns, &check).unwrap());
    let reply = events::ReplyTime {
        thread: "t".into(),
        output_at: 100,
    };
    events::put_reply(&tx, ns, &reply).unwrap();
    tx.commit().unwrap();
    assert_eq!(events::summaries(&c, ns).unwrap(), [s]);
    assert_eq!(events::feedback(&c, ns, 1).unwrap(), [feedback]);
    assert_eq!(events::profile_turns(&c, "o").unwrap(), [turn]);
    assert_eq!(events::attached(&c, ns).unwrap(), [thread]);
    assert_eq!(events::checks(&c, ns, "t").unwrap(), [check]);
    assert_eq!(events::replies(&c, ns).unwrap(), [reply]);
    assert!(events::detach(&c, ns, "t").unwrap());
    assert!(events::checks(&c, ns, "t").unwrap().is_empty());
    events::record_read(&c, ns, "lookup", Some("repo"), 1, 0.).unwrap();
    events::record_read(&c, ns, "lookup", None, 0, 1.).unwrap();
    let counts = events::read_counts(&c, ns).unwrap();
    assert_eq!(
        (
            counts[0].reads,
            counts[0].hits,
            counts[0].repository.as_deref()
        ),
        (2, 1, Some("repo"))
    );
    let edit = events::edit(&mut c, ns, 0, Some("changed")).unwrap();
    assert_eq!(edit.summaries_invalidated, 1);
    assert_eq!(events::feedback(&c, ns, 1).unwrap()[0].target_seq, None);
}
#[test]
fn writer_identity_races_and_pinned_snapshot() {
    let d = tempdir().unwrap();
    let path = d.path().join("db");
    let mut reader = sqlite::open(&path, OpenMode::ReadWriteCreate, "n").unwrap();
    let prior = evidence::ReadView::open(&mut reader, "n", None).unwrap();
    let outcomes = std::thread::scope(|scope| {
        let mut workers = Vec::new();
        for _ in 0..4 {
            workers.push(scope.spawn(|| {
                let mut c = sqlite::open(&path, OpenMode::ReadWriteExisting, "n").unwrap();
                events::admit(&mut c, "n", &fact("k", "v", Some("id")), 0.).unwrap()
            }));
        }
        workers
            .into_iter()
            .map(|w| w.join().unwrap())
            .collect::<Vec<_>>()
    });
    assert_eq!(outcomes.iter().filter(|e| !e.duplicate).count(), 1);
    assert!(outcomes.iter().all(|e| e.event.id == 1));
    assert!(!prior.probe("k").unwrap().exists);
    drop(prior);
    let explicit = events::admit(&mut reader, "n", &fact("k", "v", Some("second")), 1.).unwrap();
    assert!(!explicit.duplicate);
    assert_eq!(explicit.event.id, 2);
    assert!(
        events::admit(&mut reader, "n", &fact("k", "v", None), 2.)
            .unwrap()
            .duplicate
    );
}
#[test]
fn sql_and_promoted_model_retries_keep_the_same_authority() {
    for mode in [RegisterPromotionMode::Off, RegisterPromotionMode::Auto] {
        let d = tempdir().unwrap();
        let path = d.path().join("db");
        let mut c = sqlite::open(&path, OpenMode::ReadWriteCreate, "n").unwrap();
        let (row, created) = models::create(&mut c, Some(&path), mode, &model()).unwrap();
        assert!(created);
        assert_eq!(
            row.slot_index.is_some(),
            cfg!(unix) && mode == RegisterPromotionMode::Auto
        );
        for (expected, count) in [(0, 1), (1, 3)] {
            let digest = format!("{:064x}", 1 + expected);
            let (row, duplicate) = models::advance(
                &mut c,
                Some(&path),
                mode,
                "n",
                "counter",
                expected,
                count,
                &digest,
                |_| {
                    Ok(models::Transition {
                        bits: 9,
                        payload: vec![0, (expected + count) as u8],
                    })
                },
            )
            .unwrap();
            assert!(!duplicate);
            assert_eq!(row.version, expected + count);
            let (retry, duplicate) = models::advance(
                &mut c,
                Some(&path),
                RegisterPromotionMode::Off,
                "n",
                "counter",
                expected,
                count,
                &digest,
                |_| panic!("replayed"),
            )
            .unwrap();
            assert!(duplicate);
            assert_eq!(retry.version, row.version);
            assert_eq!(retry.payload, row.payload);
            assert_eq!(retry.slot_index, row.slot_index);
            assert!(
                models::advance(
                    &mut c,
                    Some(&path),
                    mode,
                    "n",
                    "counter",
                    expected,
                    count,
                    &"ff".repeat(32),
                    |_| panic!()
                )
                .is_err()
            );
        }
        let row = models::read(&c, Some(&path), "n", "counter").unwrap();
        assert_eq!(row.payload, [0, 4]);
        assert_eq!(row.version, 4);
    }
}
#[cfg(windows)]
#[test]
fn unsupported_authoritative_slot_preserves_closed_files() {
    let d = tempdir().unwrap();
    let db = d.path().join("db");
    let dir = d.path().join("db.sidecars");
    let file = dir.join(arena::filename("n"));
    fs::create_dir(&dir).unwrap();
    fs::write(
        &file,
        fixture_bytes(&contract()["binary_fixtures"]["width_9_arena"]),
    )
    .unwrap();
    let mut c = sqlite::open(&db, OpenMode::ReadWriteCreate, "n").unwrap();
    models::create(&mut c, Some(&db), RegisterPromotionMode::Off, &model()).unwrap();
    c.execute("UPDATE finite_models SET slot_index=0", [])
        .unwrap();
    drop(c);
    let closed = fs::read(&db).unwrap();
    let authoritative = fs::read(&file).unwrap();
    for mode in [RegisterPromotionMode::Auto, RegisterPromotionMode::Off] {
        let mut c = sqlite::open(&db, OpenMode::ReadWriteExisting, "n").unwrap();
        assert_eq!(
            models::read(&c, Some(&db), "n", "counter")
                .unwrap_err()
                .class,
            ErrorClass::UnsupportedArena
        );
        for expected in [1, 2] {
            assert_eq!(
                models::advance(
                    &mut c,
                    Some(&db),
                    mode,
                    "n",
                    "counter",
                    expected,
                    1,
                    &"ab".repeat(32),
                    |_| panic!()
                )
                .unwrap_err()
                .class,
                ErrorClass::UnsupportedArena
            );
        }
        drop(c);
        assert_eq!(closed, fs::read(&db).unwrap());
        assert_eq!(authoritative, fs::read(&file).unwrap());
    }
}
