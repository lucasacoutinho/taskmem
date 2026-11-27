use super::{driver::*, faults::*};
use serde_json::{Value, json};
use std::{collections::BTreeSet, path::Path};
use tempfile::tempdir;

const POINT: &str = "snapshot_barrier";
const DB: &str = "taskmem.sqlite3";
const SIDE: &str = "taskmem.sqlite3.sidecars";

fn seed(root: &Path, arenas: bool) {
    run(
        root,
        &["note", "snapshot evidence", "--idempotency-key", "anchor"],
    );
    #[cfg(unix)]
    if arenas {
        for ns in ["default", "second"] {
            use taskmem::service::{Store, StoreConfig};
            let mut s = Store::open(StoreConfig::new(root.join("store"), ns)).unwrap();
            s.model_create("port", "register", &serde_json::from_str(SPEC).unwrap())
                .unwrap();
            s.model_advance("port", 0, &json!(1)).unwrap();
        }
    }
    #[cfg(not(unix))]
    assert!(!arenas);
}

fn edges(op: &str, arenas: bool) -> Vec<Value> {
    let mut steps = vec![("file", DB.to_owned())];
    if arenas {
        let mut files = ["default", "second"].map(taskmem::storage::arena::filename);
        files.sort();
        steps.extend(files.map(|f| ("file", format!("{SIDE}/{f}"))));
        steps.push(("nested_directory", SIDE.into()));
    }
    if op == "backup" {
        steps.extend([
            ("staging_root", ".".into()),
            ("manifest_file", "manifest.json".into()),
        ]);
    }
    steps.extend([
        ("staging_root", ".".into()),
        ("publish", ".".into()),
        ("published_root", ".".into()),
        ("destination_parent", "..".into()),
    ]);
    steps
        .into_iter()
        .flat_map(|(kind, object)| {
            ["before", "after"]
                .map(|edge| json!({"operation":op,"kind":kind,"object":object,"edge":edge}))
        })
        .collect()
}

// Keep modeled writeback separate from the kernel's still-readable page cache.
// A file flush seals its contents, a directory flush seals its children's names,
// and a parent-directory flush makes the final destination name durable.
fn complete_after_loss(trace: &[Value], required: &[Value]) -> bool {
    let mut files = BTreeSet::new();
    let mut names = false;
    let mut arena_names = false;
    let mut published = false;
    let mut durable_name = false;
    for e in trace.iter().filter(|e| e["edge"] == "after") {
        match e["kind"].as_str().unwrap() {
            "file" | "manifest_file" => {
                files.insert(e["object"].as_str().unwrap());
            }
            "nested_directory" => arena_names = true,
            "staging_root" | "published_root" => names = true,
            "publish" => published = true,
            "destination_parent" => durable_name = published,
            k => panic!("unknown barrier {k}"),
        }
    }
    durable_name
        && names
        && required.iter().all(|e| match e["kind"].as_str().unwrap() {
            "file" | "manifest_file" => files.contains(e["object"].as_str().unwrap()),
            "nested_directory" => arena_names,
            _ => true,
        })
}

fn saved_input(root: &Path) -> Value {
    run(root, &["export"])
}
fn destination(root: &Path, tag: &str) -> String {
    let stage = tempdir_in(root, tag);
    stage.join("output").to_str().unwrap().into()
}
fn tempdir_in(root: &Path, tag: &str) -> std::path::PathBuf {
    tempfile::Builder::new()
        .prefix(tag)
        .tempdir_in(root)
        .unwrap()
        .keep()
}
#[test]
fn recovery_snapshot_publication() {
    for arenas in if cfg!(unix) {
        &[false, true][..]
    } else {
        &[false][..]
    } {
        let dir = tempdir().unwrap();
        let root = dir.path();
        seed(root, *arenas);
        let input = saved_input(root);
        let trusted = run(root, &["backup", "trusted"])["manifest_sha256"]
            .as_str()
            .unwrap()
            .to_owned();
        for op in ["backup", "restore"] {
            let expected = edges(op, *arenas);
            let args = |dest: String| {
                if op == "backup" {
                    vec![op.to_owned(), dest]
                } else {
                    vec![
                        op.to_owned(),
                        "trusted".into(),
                        dest,
                        "--manifest-sha256".into(),
                        trusted.clone(),
                    ]
                }
            };
            let spawn = |dest: &str, rules: Vec<Value>| {
                let args = args(dest.into());
                let refs = args.iter().map(String::as_str).collect::<Vec<_>>();
                Actor::start(root, op, &refs, rules, None)
            };
            let dest = destination(root, "complete");
            let observe = json!({"point":POINT});
            let mut a = spawn(&dest, vec![observe.clone()]);
            let mut trace = vec![];
            for edge in &expected {
                let detail = a.at(POINT)["detail"].clone();
                assert_eq!(&detail, edge);
                trace.push(detail);
                a.resume();
            }
            assert_eq!(a.end(0)["manifest_sha256"], trusted);
            assert!(complete_after_loss(&trace, &expected));
            assert!(
                !complete_after_loss(&trace[..trace.len() - 1], &expected),
                "early receipt must fail"
            );
            let restored = if op == "backup" {
                let out = destination(root, "checked");
                run(
                    root,
                    &["restore", &dest, &out, "--manifest-sha256", &trusted],
                );
                out
            } else {
                dest
            };
            let db = Path::new(&restored).join(DB);
            assert_eq!(run(root, &["--db", db.to_str().unwrap(), "export"]), input);
            if *arenas {
                for ns in ["default", "second"] {
                    assert_eq!(
                        run(
                            root,
                            &[
                                "--db",
                                db.to_str().unwrap(),
                                "--namespace",
                                ns,
                                "model-advance",
                                "port",
                                "0",
                                "1"
                            ]
                        )["duplicate"],
                        true
                    );
                }
            }
            for (i, edge) in expected.iter().enumerate() {
                let occurrence = expected[..=i].iter().filter(|e| *e == edge).count();
                let select = |action: &str| json!({"point":POINT,"snapshot":edge,"occurrence":occurrence,"action":action});
                let dest = destination(root, "crash");
                let mut a = spawn(&dest, vec![select("continue")]);
                assert_eq!(a.at(POINT)["detail"], *edge);
                a.child.kill();
                let published = expected[..=i]
                    .iter()
                    .any(|e| e["kind"] == "publish" && e["edge"] == "after");
                assert_eq!(Path::new(&dest).exists(), published);
                // A before-edge has not executed its I/O. All other unflushed bytes
                // may disappear on power loss even if SIGKILL left the path visible.
                let survivable = complete_after_loss(&expected[..=i], &expected);
                assert_eq!(survivable, i + 1 == expected.len());
                if edge["edge"] != "before" {
                    continue;
                }
                let dest = destination(root, "error");
                let mut a = spawn(&dest, vec![select("fail(EIO)")]);
                a.at(POINT);
                a.resume();
                let err = a.end(1);
                assert_eq!(err["type"], "OSError");
                assert_eq!(
                    err["error"]
                        .as_str()
                        .unwrap()
                        .starts_with("publication outcome unknown"),
                    published
                );
                assert_eq!(Path::new(&dest).exists(), published);
                if edge["kind"] == "publish" {
                    continue;
                }
                let dest = destination(root, "omit");
                let mut a = spawn(&dest, vec![observe.clone(), select("omit")]);
                let mut actual = Vec::new();
                for (j, e) in expected.iter().enumerate() {
                    if j == i + 1 {
                        continue;
                    }
                    let d = a.at(POINT)["detail"].clone();
                    assert_eq!(&d, e);
                    actual.push(d);
                    a.resume();
                    if j == i {
                        a.at(POINT);
                        a.resume();
                    }
                }
                assert_eq!(a.end(0)["manifest_sha256"], trusted);
                assert_ne!(actual, expected, "missing barrier accepted");
                if matches!(
                    edge["kind"].as_str(),
                    Some("file" | "manifest_file" | "nested_directory" | "destination_parent")
                ) {
                    assert!(
                        !complete_after_loss(&actual, &expected),
                        "missing persistence dependency"
                    );
                }
            }
            assert_eq!(saved_input(root), input);
        }
    }
}
