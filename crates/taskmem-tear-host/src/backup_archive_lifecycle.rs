use crate::lifecycle::{Lifecycle, checked, generated};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{collections::BTreeMap, path::PathBuf};
use taskmem::{
    domain::{ErrorClass, EventKind},
    service::{
        Store, StoreConfig,
        backup::{backup, restore},
    },
    storage::events::Note,
};
use tear_host::{Choice, Failure, g};
use tempfile::TempDir;

pub struct BackupArchiveLifecycle;

const KEYS: [&str; 3] = ["env", "owner", "release"];
const VALS: [&str; 4] = ["alpha", "beta", "gamma", "delta"];
const MODELS: [&str; 2] = ["fsm-a", "fsm-b"];
const SYMBOLS: [&str; 2] = ["a", "b"];

fn machine_spec() -> serde_json::Value {
    json!({
        "alphabet": ["a", "b"],
        "old": {"initial": 0, "transitions": [[1, 0], [1, 1]], "outputs": [0, 1]},
        "candidates": [
            {"initial": 0, "transitions": [[1, 0], [1, 1]], "outputs": [0, 1]},
            {"initial": 0, "transitions": [[0, 1], [1, 0]], "outputs": [0, 1]}
        ]
    })
}

fn flip_first_hex(s: &str) -> String {
    let mut chars: Vec<char> = s.chars().collect();
    if let Some(first) = chars.first_mut() {
        *first = if *first == '0' { '1' } else { '0' };
    }
    chars.into_iter().collect()
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Action {
    PutFact { key: usize, val: usize },
    PutNote { val: usize },
    Revise { seq: usize, val: usize },
    CreateModel { model: usize },
    AdvanceModel { model: usize, sym: usize },
    BackupRestore { tamper_manifest: bool },
    ArchiveRoundtrip,
}

#[derive(Clone, Serialize)]
struct ModelEvent {
    seq: i64,
    is_fact: bool,
    key: Option<String>,
    text: String,
    admitted_fact_hash: Option<(String, String)>,
    superseded: bool,
}

#[derive(Default, Serialize)]
pub struct Model {
    events: Vec<ModelEvent>,
    models: BTreeMap<String, u64>,
}

impl Model {
    fn current_facts(&self) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        for ev in &self.events {
            if ev.is_fact
                && !ev.superseded
                && let Some(k) = &ev.key
            {
                out.insert(k.clone(), ev.text.clone());
            }
        }
        out
    }
}

pub struct App {
    dir: TempDir,
    db_path: PathBuf,
    store: Store,
    op_counter: usize,
}

impl Default for App {
    fn default() -> Self {
        let dir = TempDir::new().expect("create temp dir");
        let db_path = dir.path().join("source.sqlite3");
        let store = Store::open(StoreConfig::new(&db_path, "tear-backup")).expect("open store");
        Self {
            dir,
            db_path,
            store,
            op_counter: 0,
        }
    }
}

struct StoreSnapshot {
    event_count: usize,
    facts: BTreeMap<String, String>,
    models: BTreeMap<String, u64>,
}

impl App {
    fn next_path(&mut self, prefix: &str) -> PathBuf {
        self.op_counter += 1;
        self.dir
            .path()
            .join(format!("{prefix}-{}", self.op_counter))
    }

    fn snapshot_store(store: &mut Store) -> Result<StoreSnapshot, Failure> {
        let stats = checked("stats", store.stats())?;
        let event_count = stats["source_count"].as_u64().unwrap() as usize;
        let keys: Vec<String> = KEYS.iter().map(|k| (*k).to_owned()).collect();
        let lookup = checked("lookup", store.lookup(&keys, keys.len(), None))?;
        let mut facts = BTreeMap::new();
        if let Some(obj) = lookup["answer"].as_object() {
            for (k, v) in obj {
                if let Some(s) = v.as_str() {
                    facts.insert(k.clone(), s.to_owned());
                }
            }
        }
        let listed = checked("model_list", store.model_list(16, ""))?;
        let mut models = BTreeMap::new();
        for row in listed["models"].as_array().unwrap() {
            let name = row["name"].as_str().unwrap().to_owned();
            let version = row["version"].as_u64().unwrap();
            models.insert(name, version);
        }
        Ok(StoreSnapshot {
            event_count,
            facts,
            models,
        })
    }
}

#[derive(Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Observation {
    FactAdmitted {
        seq: i64,
    },
    NoteAdmitted {
        seq: i64,
    },
    Edited {
        changed: bool,
    },
    ModelCreated {
        created: bool,
    },
    ModelAdvanced {
        version: u64,
    },
    BackupTamperedRejected,
    SnapshotVerified {
        event_count: usize,
        facts: BTreeMap<String, String>,
        models: BTreeMap<String, u64>,
    },
}

impl Lifecycle for BackupArchiveLifecycle {
    const ID: &str = "backup_archive_lifecycle";
    const DESCRIPTION: &str = "Verify physical backup/restore manifest digests and logical archive round-trips preserve facts, events, and persistent models";
    type Action = Action;
    type Model = Model;
    type App = App;
    type Observation = Observation;

    fn choices(model: &Model) -> Vec<Choice<Action>> {
        let mut choices = vec![
            generated(
                "put_fact",
                [
                    ("key", g::int(0, KEYS.len() as i64 - 1)),
                    ("val", g::int(0, VALS.len() as i64 - 1)),
                ],
            )
            .weight(4),
            generated("put_note", [("val", g::int(0, VALS.len() as i64 - 1))]).weight(2),
            generated(
                "create_model",
                [("model", g::int(0, MODELS.len() as i64 - 1))],
            )
            .weight(2),
            generated("backup_restore", [("tamper_manifest", g::boolean())]).weight(3),
            generated("archive_roundtrip", []).weight(2),
        ];
        if !model.events.is_empty() {
            let max_seq = model.events.len() as i64 - 1;
            choices.push(
                generated(
                    "revise",
                    [
                        ("seq", g::int(0, max_seq)),
                        ("val", g::int(0, VALS.len() as i64 - 1)),
                    ],
                )
                .weight(2),
            );
        }
        if !model.models.is_empty() {
            let active: Vec<usize> = MODELS
                .iter()
                .enumerate()
                .filter_map(|(idx, name)| model.models.contains_key(*name).then_some(idx))
                .collect();
            choices.push(
                generated(
                    "advance_model",
                    [
                        ("model", g::element(active)),
                        ("sym", g::int(0, SYMBOLS.len() as i64 - 1)),
                    ],
                )
                .weight(3),
            );
        }
        choices
    }

    fn advance(model: &mut Model, action: Action) -> Observation {
        match action {
            Action::PutFact { key, val } => {
                let k = KEYS[key].to_owned();
                let v = VALS[val].to_owned();
                if let Some(prev) = model.events.iter().rev().find(|ev| {
                    ev.is_fact && !ev.superseded && ev.key.as_deref() == Some(k.as_str())
                }) && prev.admitted_fact_hash.as_ref() == Some(&(k.clone(), v.clone()))
                {
                    return Observation::FactAdmitted { seq: prev.seq };
                }
                for ev in model.events.iter_mut().rev() {
                    if ev.is_fact && !ev.superseded && ev.key.as_deref() == Some(k.as_str()) {
                        ev.superseded = true;
                        break;
                    }
                }
                let seq = model.events.len() as i64;
                model.events.push(ModelEvent {
                    seq,
                    is_fact: true,
                    key: Some(k.clone()),
                    text: v.clone(),
                    admitted_fact_hash: Some((k, v)),
                    superseded: false,
                });
                Observation::FactAdmitted { seq }
            }
            Action::PutNote { val } => {
                let seq = model.events.len() as i64;
                model.events.push(ModelEvent {
                    seq,
                    is_fact: false,
                    key: None,
                    text: VALS[val].to_owned(),
                    admitted_fact_hash: None,
                    superseded: false,
                });
                Observation::NoteAdmitted { seq }
            }
            Action::Revise { seq, val } => {
                let target = VALS[val];
                let ev = &mut model.events[seq];
                if ev.text == target {
                    return Observation::Edited { changed: false };
                }
                ev.text = target.to_owned();
                ev.admitted_fact_hash = None;
                Observation::Edited { changed: true }
            }
            Action::CreateModel { model: m } => {
                let name = MODELS[m].to_owned();
                let created = !model.models.contains_key(&name);
                model.models.entry(name).or_insert(0);
                Observation::ModelCreated { created }
            }
            Action::AdvanceModel { model: m, .. } => {
                let name = MODELS[m];
                let ver = model.models.get_mut(name).unwrap();
                *ver += 1;
                Observation::ModelAdvanced { version: *ver }
            }
            Action::BackupRestore { tamper_manifest } => {
                if tamper_manifest {
                    Observation::BackupTamperedRejected
                } else {
                    Observation::SnapshotVerified {
                        event_count: model.events.len(),
                        facts: model.current_facts(),
                        models: model.models.clone(),
                    }
                }
            }
            Action::ArchiveRoundtrip => Observation::SnapshotVerified {
                event_count: model.events.len(),
                facts: model.current_facts(),
                models: model.models.clone(),
            },
        }
    }

    fn apply(app: &mut App, action: Action) -> Result<Observation, Failure> {
        match action {
            Action::PutFact { key, val } => {
                let v = checked("fact", app.store.fact(KEYS[key], VALS[val], None))?;
                Ok(Observation::FactAdmitted {
                    seq: v["seq"].as_i64().unwrap(),
                })
            }
            Action::PutNote { val } => {
                let v = checked(
                    "note",
                    app.store.note(&Note {
                        text: VALS[val].to_owned(),
                        key: None,
                        kind: EventKind::Note,
                        idempotency_key: None,
                        source: None,
                        tags: vec![],
                        pin: false,
                        event_time: None,
                    }),
                )?;
                Ok(Observation::NoteAdmitted {
                    seq: v["seq"].as_i64().unwrap(),
                })
            }
            Action::Revise { seq, val } => {
                let v = checked("revise", app.store.revise(seq as i64, VALS[val]))?;
                Ok(Observation::Edited {
                    changed: v["changed"].as_bool().unwrap(),
                })
            }
            Action::CreateModel { model: m } => {
                let v = checked(
                    "model_create",
                    app.store
                        .model_create(MODELS[m], "machine", &machine_spec()),
                )?;
                Ok(Observation::ModelCreated {
                    created: v["created"].as_bool().unwrap(),
                })
            }
            Action::AdvanceModel { model: m, sym } => {
                let name = MODELS[m];
                let current = checked("model_read", app.store.model_read(name, None))?;
                let expected = current["version"].as_u64().unwrap();
                let v = checked(
                    "model_advance",
                    app.store
                        .model_advance(name, expected, &json!(SYMBOLS[sym])),
                )?;
                Ok(Observation::ModelAdvanced {
                    version: v["version"].as_u64().unwrap(),
                })
            }
            Action::BackupRestore { tamper_manifest } => {
                let bundle = app.next_path("bundle");
                let receipt = checked("backup", backup(&app.db_path, &bundle))?;
                let digest = receipt["manifest_sha256"].as_str().unwrap().to_owned();
                let dest = app.next_path("restored");
                if tamper_manifest {
                    let bad = flip_first_hex(&digest);
                    match restore(&bundle, &dest, &bad) {
                        Err(e) if e.class == ErrorClass::Record => {
                            return Ok(Observation::BackupTamperedRejected);
                        }
                        Ok(_) => {
                            return Err(Failure::assert(
                                "backup_restore",
                                "tampered manifest digest unexpectedly succeeded",
                            ));
                        }
                        Err(e) => {
                            return Err(Failure::assert(
                                "backup_restore",
                                format!("unexpected error class for tampered manifest: {e}"),
                            ));
                        }
                    }
                }
                checked("restore", restore(&bundle, &dest, &digest))?;
                let restored_db = dest.join("taskmem.sqlite3");
                let mut reopened = checked(
                    "open_restored",
                    Store::open_read_only(&restored_db, "tear-backup"),
                )?;
                let snap = App::snapshot_store(&mut reopened)?;
                // Verify each persistent model's readout also matches the source store.
                for name in snap.models.keys() {
                    let want = checked("source.model_read", app.store.model_read(name, None))?;
                    let got = checked("restored.model_read", reopened.model_read(name, None))?;
                    if want != got {
                        return Err(Failure::assert(
                            "backup_restore",
                            format!("model {name} readout diverged after restore"),
                        ));
                    }
                }
                Ok(Observation::SnapshotVerified {
                    event_count: snap.event_count,
                    facts: snap.facts,
                    models: snap.models,
                })
            }
            Action::ArchiveRoundtrip => {
                let archive_path = app.next_path("archive.json.gz");
                checked("export_archive", app.store.export_archive(&archive_path))?;
                let fresh_db = app.next_path("imported.sqlite3");
                let mut imported = checked(
                    "open_import_target",
                    Store::open(StoreConfig::new(&fresh_db, "tear-backup")),
                )?;
                checked("import_archive", imported.import_archive(&archive_path))?;
                let snap = App::snapshot_store(&mut imported)?;
                for name in snap.models.keys() {
                    let want = checked("source.model_read", app.store.model_read(name, None))?;
                    let got = checked("imported.model_read", imported.model_read(name, None))?;
                    if want != got {
                        return Err(Failure::assert(
                            "archive_roundtrip",
                            format!("model {name} readout diverged after archive import"),
                        ));
                    }
                }
                Ok(Observation::SnapshotVerified {
                    event_count: snap.event_count,
                    facts: snap.facts,
                    models: snap.models,
                })
            }
        }
    }
}
