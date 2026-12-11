use crate::lifecycle::{Lifecycle, checked, generated};
use serde::{Deserialize, Serialize};
use std::{
    fs::{self, OpenOptions},
    io::{Seek, SeekFrom, Write},
    path::PathBuf,
};
use taskmem::{
    domain::{ErrorClass, EventKind},
    service::{Store, StoreConfig},
    storage::events::Note,
};
use tear_host::{Choice, Failure, g};
use tempfile::TempDir;

pub struct MetricIndexLifecycle;

const TOPICS: [&str; 6] = [
    "sqlite write ahead log checkpoint recovery",
    "dyadic summary tree merge zoom verification",
    "euclidean metric prototype covering radius index",
    "scoped agent profile commit push authority",
    "arena double buffer crc32c torn write generation",
    "wake budget priority cap hybrid lexical demand",
];

const QUERIES: [&str; 4] = [
    "sqlite checkpoint recovery",
    "metric covering radius",
    "arena crc32c generation",
    "wake hybrid demand",
];

fn fixed_clock() -> f64 {
    1_700_000_000.0
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Action {
    WriteNote { topic: usize },
    Revise { seq: usize, topic: usize },
    Redact { seq: usize },
    Consolidate { k: usize, seed: i64 },
    RecallMetric { query: usize, limit: usize },
    CorruptSidecar { truncate: bool },
}

#[derive(Clone, Serialize)]
struct ModelNote {
    text: String,
    redacted: bool,
}

#[derive(Default, Serialize)]
pub struct Model {
    notes: Vec<ModelNote>,
    has_snapshot: bool,
    index_fresh: bool,
    corrupted: bool,
}

impl Model {
    fn active_count(&self) -> usize {
        self.notes.iter().filter(|n| !n.redacted).count()
    }
}

pub struct App {
    _dir: TempDir,
    db_path: PathBuf,
    indexed: Store,
    reference: Store,
}

impl Default for App {
    fn default() -> Self {
        let dir = TempDir::new().expect("create temp dir");
        let db_path = dir.path().join("metric.sqlite3");
        let indexed =
            Store::open_with_clock(StoreConfig::new(&db_path, "tear-metric"), fixed_clock)
                .expect("open file-backed store");
        let reference =
            Store::open_with_clock(StoreConfig::new(":memory:", "tear-metric"), fixed_clock)
                .expect("open reference store");
        Self {
            _dir: dir,
            db_path,
            indexed,
            reference,
        }
    }
}

impl App {
    fn reopen_indexed(&mut self) -> Result<(), Failure> {
        self.indexed = checked(
            "reopen_indexed",
            Store::open_with_clock(StoreConfig::new(&self.db_path, "tear-metric"), fixed_clock),
        )?;
        Ok(())
    }

    fn sidecars_dir(&self) -> PathBuf {
        let mut p = self.db_path.as_os_str().to_owned();
        p.push(".sidecars");
        PathBuf::from(p)
    }
}

#[derive(Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Observation {
    Written {
        seq: i64,
    },
    Edited {
        changed: bool,
    },
    ReviseRedactedRejected,
    Consolidated,
    Recalled {
        parity_exact: bool,
        index_status: String,
    },
    Corrupted {
        mutated_files: bool,
    },
}

impl Lifecycle for MetricIndexLifecycle {
    const ID: &str = "metric_index_lifecycle";
    const DESCRIPTION: &str = "Verify consolidated TMIDX001 metric recall matches exhaustive search and fails closed on corrupt sidecars";
    type Action = Action;
    type Model = Model;
    type App = App;
    type Observation = Observation;

    fn choices(model: &Model) -> Vec<Choice<Action>> {
        let mut choices = vec![
            generated(
                "write_note",
                [("topic", g::int(0, TOPICS.len() as i64 - 1))],
            )
            .weight(5),
            generated(
                "recall_metric",
                [
                    ("query", g::int(0, QUERIES.len() as i64 - 1)),
                    ("limit", g::int(1, 6)),
                ],
            )
            .weight(4),
        ];
        if !model.notes.is_empty() {
            let max_seq = model.notes.len() as i64 - 1;
            choices.push(
                generated(
                    "revise",
                    [
                        ("seq", g::int(0, max_seq)),
                        ("topic", g::int(0, TOPICS.len() as i64 - 1)),
                    ],
                )
                .weight(2),
            );
            choices.push(generated("redact", [("seq", g::int(0, max_seq))]).weight(2));
        }
        if model.active_count() > 0 {
            choices.push(
                generated("consolidate", [("k", g::int(1, 4)), ("seed", g::int(0, 7))]).weight(3),
            );
        }
        if model.index_fresh && !model.corrupted {
            choices.push(generated("corrupt_sidecar", [("truncate", g::boolean())]).weight(2));
        }
        choices
    }

    fn advance(model: &mut Model, action: Action) -> Observation {
        match action {
            Action::WriteNote { topic } => {
                let seq = model.notes.len() as i64;
                model.notes.push(ModelNote {
                    text: TOPICS[topic].to_owned(),
                    redacted: false,
                });
                model.index_fresh = false;
                Observation::Written { seq }
            }
            Action::Revise { seq, topic } => {
                let target = TOPICS[topic];
                let note = &mut model.notes[seq];
                if note.redacted {
                    return Observation::ReviseRedactedRejected;
                }
                if note.text == target {
                    return Observation::Edited { changed: false };
                }
                note.text = target.to_owned();
                model.has_snapshot = false;
                model.index_fresh = false;
                model.corrupted = false;
                Observation::Edited { changed: true }
            }
            Action::Redact { seq } => {
                let note = &mut model.notes[seq];
                if note.redacted {
                    return Observation::Edited { changed: false };
                }
                note.redacted = true;
                note.text = "[redacted by user]".to_owned();
                model.has_snapshot = false;
                model.index_fresh = false;
                model.corrupted = false;
                Observation::Edited { changed: true }
            }
            Action::Consolidate { .. } => {
                model.has_snapshot = true;
                model.index_fresh = true;
                model.corrupted = false;
                Observation::Consolidated
            }
            Action::RecallMetric { .. } => {
                let index_status = if model.index_fresh && !model.corrupted {
                    "fresh"
                } else if !model.has_snapshot {
                    "absent: exhaustive fallback"
                } else {
                    "stale: exhaustive fallback"
                }
                .to_owned();
                Observation::Recalled {
                    parity_exact: true,
                    index_status,
                }
            }
            Action::CorruptSidecar { .. } => {
                model.index_fresh = false;
                model.corrupted = true;
                Observation::Corrupted {
                    mutated_files: true,
                }
            }
        }
    }

    fn apply(app: &mut App, action: Action) -> Result<Observation, Failure> {
        match action {
            Action::WriteNote { topic } => {
                let note = Note {
                    text: TOPICS[topic].to_owned(),
                    key: None,
                    kind: EventKind::Note,
                    idempotency_key: None,
                    source: None,
                    tags: vec![],
                    pin: false,
                    event_time: None,
                };
                let lhs = checked("indexed.note", app.indexed.note(&note))?;
                let rhs = checked("reference.note", app.reference.note(&note))?;
                let seq = lhs["seq"].as_i64().unwrap();
                if rhs["seq"].as_i64() != Some(seq) {
                    return Err(Failure::assert("write_note", "seq diverged from reference"));
                }
                Ok(Observation::Written { seq })
            }
            Action::Revise { seq, topic } => {
                match (
                    app.indexed.revise(seq as i64, TOPICS[topic]),
                    app.reference.revise(seq as i64, TOPICS[topic]),
                ) {
                    (Ok(lhs), Ok(rhs)) => {
                        if lhs["changed"] != rhs["changed"] {
                            return Err(Failure::assert(
                                "revise",
                                "changed diverged from reference",
                            ));
                        }
                        Ok(Observation::Edited {
                            changed: lhs["changed"].as_bool().unwrap(),
                        })
                    }
                    (Err(a), Err(b))
                        if a.class == ErrorClass::Invalid && b.class == ErrorClass::Invalid =>
                    {
                        Ok(Observation::ReviseRedactedRejected)
                    }
                    (lhs, rhs) => Err(Failure::assert(
                        "revise",
                        format!("revise diverged: indexed={lhs:?}, reference={rhs:?}"),
                    )),
                }
            }
            Action::Redact { seq } => {
                let lhs = checked("indexed.redact", app.indexed.redact(seq as i64))?;
                let rhs = checked("reference.redact", app.reference.redact(seq as i64))?;
                if lhs["changed"] != rhs["changed"] {
                    return Err(Failure::assert("redact", "changed diverged from reference"));
                }
                Ok(Observation::Edited {
                    changed: lhs["changed"].as_bool().unwrap(),
                })
            }
            Action::Consolidate { k, seed } => {
                checked("consolidate", app.indexed.consolidate(k, seed, 4))?;
                Ok(Observation::Consolidated)
            }
            Action::RecallMetric { query, limit } => {
                let q = QUERIES[query];
                let lhs = checked(
                    "indexed.recall",
                    app.indexed.recall(q, limit, 8_000, "metric", false),
                )?;
                let rhs = checked(
                    "reference.recall",
                    app.reference.recall(q, limit, 8_000, "metric", false),
                )?;
                let seqs = |v: &serde_json::Value| -> Vec<i64> {
                    v["matches"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|m| m["seq"].as_i64().unwrap())
                        .collect()
                };
                let parity_exact = seqs(&lhs) == seqs(&rhs);
                let index_status = lhs["retrieval"]["index_status"]
                    .as_str()
                    .unwrap_or("")
                    .to_owned();
                Ok(Observation::Recalled {
                    parity_exact,
                    index_status,
                })
            }
            Action::CorruptSidecar { truncate } => {
                let sidecars = app.sidecars_dir();
                let mut mutated = false;
                if let Ok(entries) = fs::read_dir(&sidecars) {
                    for entry in entries.flatten() {
                        let path = entry.path();
                        if path.extension().is_some_and(|ext| ext == "tmidx") {
                            let mut file = checked(
                                "open_tmidx",
                                OpenOptions::new().read(true).write(true).open(&path),
                            )?;
                            if truncate {
                                checked("truncate_tmidx", file.set_len(24))?;
                            } else {
                                checked("seek_tmidx", file.seek(SeekFrom::Start(0)))?;
                                checked("corrupt_tmidx", file.write_all(b"BADMAGIC"))?;
                            }
                            checked("sync_tmidx", file.sync_all())?;
                            mutated = true;
                        }
                    }
                }
                app.reopen_indexed()?;
                Ok(Observation::Corrupted {
                    mutated_files: mutated,
                })
            }
        }
    }
}
