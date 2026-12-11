use crate::lifecycle::{Lifecycle, checked, generated};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet};
use taskmem::{
    domain::{Claim, ErrorClass, EventKind},
    service::Store,
    storage::events::Note,
};
use tear_host::{Choice, Failure, g};

pub struct EvidenceLifecycle;

const KEYS: [&str; 4] = ["alpha", "beta", "gamma", "delta"];
const VALS: [&str; 4] = ["v0", "value-1", "longer-value-222", "v3"];
const IDEMS: [&str; 3] = ["idem-a", "idem-b", "idem-c"];

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Action {
    PutFact {
        key: usize,
        val: usize,
        idem: Option<usize>,
    },
    PutNote {
        val: usize,
    },
    Revise {
        seq: usize,
        val: usize,
    },
    Redact {
        seq: usize,
    },
    LookupLatest {
        k0: usize,
        k1: usize,
        max_reads: usize,
    },
    LookupPinned {
        pin_idx: usize,
        key: usize,
    },
    VerifyRepeated {
        key: usize,
        expect_val: usize,
        max_reads: usize,
    },
    ReadFact {
        key: usize,
        budget: usize,
    },
}

#[derive(Clone, Serialize)]
struct ModelEvent {
    seq: i64,
    is_fact: bool,
    redacted: bool,
    key: Option<String>,
    text: String,
    /// Original `(key, text)` when admitted as a fact; cleared on in-place revise/redact
    /// because `events.request_hash` is replaced by a revision/redaction digest.
    admitted_fact_hash: Option<(String, String)>,
    superseded_at: Option<i64>,
}

#[derive(Clone, Serialize)]
struct EditRecord {
    revision: i64,
    source_seq: i64,
}

#[derive(Default, Serialize)]
pub struct Model {
    events: Vec<ModelEvent>,
    edits: Vec<EditRecord>,
    idempotency: HashMap<String, usize>,
    saved_pins: Vec<i64>,
}

impl Model {
    fn latest_revision(&self) -> i64 {
        (self.events.len() as i64 - 1) + self.edits.len() as i64
    }

    fn edit_count_up_to(&self, rev: i64) -> i64 {
        self.edits.iter().filter(|e| e.revision <= rev).count() as i64
    }

    fn current_fact(&self, key: &str) -> Option<&str> {
        self.events
            .iter()
            .rev()
            .find(|e| {
                e.is_fact
                    && !e.redacted
                    && e.key.as_deref() == Some(key)
                    && e.superseded_at.is_none()
            })
            .map(|e| e.text.as_str())
    }

    fn historical_fact(&self, key: &str, limit: i64) -> Option<&str> {
        self.events
            .iter()
            .rev()
            .find(|e| {
                e.seq <= limit
                    && e.is_fact
                    && !e.redacted
                    && e.key.as_deref() == Some(key)
                    && e.superseded_at.is_none_or(|s| s > limit)
            })
            .map(|e| e.text.as_str())
    }
}

pub struct App {
    store: Store,
    saved_pins: Vec<i64>,
}

impl Default for App {
    fn default() -> Self {
        Self {
            store: Store::open_memory("tear-evidence").expect("open in-memory store"),
            saved_pins: Vec::new(),
        }
    }
}

#[derive(Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Observation {
    FactAdmitted {
        seq: i64,
        duplicate: bool,
    },
    Conflict,
    NoteAdmitted {
        seq: i64,
    },
    Edited {
        changed: bool,
    },
    ReviseRedactedRejected,
    Lookup {
        status: String,
        reads_used: usize,
        answer: Option<BTreeMap<String, Option<String>>>,
        revision: i64,
    },
    StalePin,
    Verify {
        status: String,
        answer: Option<bool>,
        reads_used: usize,
    },
    ReadFact {
        status: String,
        text: Option<String>,
    },
}

impl Lifecycle for EvidenceLifecycle {
    const ID: &str = "evidence_lifecycle";
    const DESCRIPTION: &str = "Verify keyed facts, idempotency conflicts, in-place edits, revision pin invalidation, and read budgets";
    type Action = Action;
    type Model = Model;
    type App = App;
    type Observation = Observation;

    fn choices(model: &Model) -> Vec<Choice<Action>> {
        let key = || ("key", g::int(0, KEYS.len() as i64 - 1));
        let val = || ("val", g::int(0, VALS.len() as i64 - 1));
        let mut choices = vec![
            generated(
                "put_fact",
                [
                    key(),
                    val(),
                    ("idem", g::option(g::int(0, IDEMS.len() as i64 - 1))),
                ],
            )
            .weight(5),
            generated("put_note", [val()]).weight(2),
            generated(
                "lookup_latest",
                [
                    ("k0", g::int(0, KEYS.len() as i64 - 1)),
                    ("k1", g::int(0, KEYS.len() as i64 - 1)),
                    ("max_reads", g::int(0, 3)),
                ],
            )
            .weight(3),
            generated(
                "verify_repeated",
                [
                    key(),
                    ("expect_val", g::int(0, VALS.len() as i64 - 1)),
                    ("max_reads", g::int(0, 2)),
                ],
            )
            .weight(3),
            generated("read_fact", [key(), ("budget", g::int(0, 20))]).weight(2),
        ];
        if !model.events.is_empty() {
            let max_seq = model.events.len() as i64 - 1;
            choices.push(generated("revise", [("seq", g::int(0, max_seq)), val()]).weight(2));
            choices.push(generated("redact", [("seq", g::int(0, max_seq))]).weight(2));
        }
        if !model.saved_pins.is_empty() {
            let max_pin = model.saved_pins.len() as i64 - 1;
            choices.push(
                generated("lookup_pinned", [("pin_idx", g::int(0, max_pin)), key()]).weight(3),
            );
        }
        choices
    }

    fn advance(model: &mut Model, action: Action) -> Observation {
        match action {
            Action::PutFact { key, val, idem } => {
                let k = KEYS[key].to_owned();
                let v = VALS[val].to_owned();
                if let Some(id_idx) = idem {
                    let idem_key = IDEMS[id_idx].to_owned();
                    if let Some(&prev_idx) = model.idempotency.get(&idem_key) {
                        let prev = &model.events[prev_idx];
                        if prev.admitted_fact_hash.as_ref() == Some(&(k, v)) {
                            return Observation::FactAdmitted {
                                seq: prev.seq,
                                duplicate: true,
                            };
                        }
                        return Observation::Conflict;
                    }
                    let seq = model.events.len() as i64;
                    if let Some(prev) = model.events.iter_mut().rev().find(|e| {
                        e.is_fact
                            && !e.redacted
                            && e.key.as_deref() == Some(k.as_str())
                            && e.superseded_at.is_none()
                    }) {
                        prev.superseded_at = Some(seq);
                    }
                    model.events.push(ModelEvent {
                        seq,
                        is_fact: true,
                        redacted: false,
                        key: Some(k.clone()),
                        text: v.clone(),
                        admitted_fact_hash: Some((k, v)),
                        superseded_at: None,
                    });
                    model.idempotency.insert(idem_key, seq as usize);
                    return Observation::FactAdmitted {
                        seq,
                        duplicate: false,
                    };
                }
                if let Some(prev) = model.events.iter().rev().find(|e| {
                    e.is_fact
                        && !e.redacted
                        && e.key.as_deref() == Some(k.as_str())
                        && e.superseded_at.is_none()
                }) && prev.admitted_fact_hash.as_ref() == Some(&(k.clone(), v.clone()))
                {
                    return Observation::FactAdmitted {
                        seq: prev.seq,
                        duplicate: true,
                    };
                }
                let seq = model.events.len() as i64;
                if let Some(prev) = model.events.iter_mut().rev().find(|e| {
                    e.is_fact
                        && !e.redacted
                        && e.key.as_deref() == Some(k.as_str())
                        && e.superseded_at.is_none()
                }) {
                    prev.superseded_at = Some(seq);
                }
                model.events.push(ModelEvent {
                    seq,
                    is_fact: true,
                    redacted: false,
                    key: Some(k.clone()),
                    text: v.clone(),
                    admitted_fact_hash: Some((k, v)),
                    superseded_at: None,
                });
                Observation::FactAdmitted {
                    seq,
                    duplicate: false,
                }
            }
            Action::PutNote { val } => {
                let seq = model.events.len() as i64;
                model.events.push(ModelEvent {
                    seq,
                    is_fact: false,
                    redacted: false,
                    key: None,
                    text: VALS[val].to_owned(),
                    admitted_fact_hash: None,
                    superseded_at: None,
                });
                Observation::NoteAdmitted { seq }
            }
            Action::Revise { seq, val } => {
                let new_text = VALS[val];
                let ev = &mut model.events[seq];
                if ev.redacted {
                    return Observation::ReviseRedactedRejected;
                }
                if ev.text == new_text {
                    return Observation::Edited { changed: false };
                }
                let was_fact = ev.is_fact;
                ev.text = new_text.to_owned();
                ev.admitted_fact_hash = None;
                if was_fact {
                    let rev = model.latest_revision() + 1;
                    model.edits.push(EditRecord {
                        revision: rev,
                        source_seq: seq as i64,
                    });
                }
                Observation::Edited { changed: true }
            }
            Action::Redact { seq } => {
                let ev = &mut model.events[seq];
                if ev.redacted {
                    return Observation::Edited { changed: false };
                }
                let was_fact = ev.is_fact;
                ev.redacted = true;
                ev.is_fact = false;
                ev.key = None;
                ev.text = "[redacted by user]".to_owned();
                ev.admitted_fact_hash = None;
                if was_fact {
                    let rev = model.latest_revision() + 1;
                    model.edits.push(EditRecord {
                        revision: rev,
                        source_seq: seq as i64,
                    });
                }
                Observation::Edited { changed: true }
            }
            Action::LookupLatest { k0, k1, max_reads } => {
                let rev = model.latest_revision();
                model.saved_pins.push(rev);
                let mut seen = HashSet::new();
                let mut distinct = Vec::new();
                for k in [KEYS[k0], KEYS[k1]] {
                    if seen.insert(k) {
                        distinct.push(k);
                    }
                }
                let reads_used = distinct.len().min(max_reads);
                let complete = reads_used == distinct.len();
                let answer = if complete {
                    let mut map = BTreeMap::new();
                    for k in distinct {
                        map.insert(k.to_owned(), model.current_fact(k).map(str::to_owned));
                    }
                    Some(map)
                } else {
                    None
                };
                Observation::Lookup {
                    status: if complete { "complete" } else { "partial" }.to_owned(),
                    reads_used,
                    answer,
                    revision: rev,
                }
            }
            Action::LookupPinned { pin_idx, key } => {
                let chosen = model.saved_pins[pin_idx];
                let limit = chosen - model.edit_count_up_to(chosen);
                let invalidated = model
                    .edits
                    .iter()
                    .any(|e| e.revision > chosen && e.source_seq <= limit);
                if invalidated {
                    return Observation::StalePin;
                }
                let k = KEYS[key];
                let mut map = BTreeMap::new();
                let val = if chosen == model.latest_revision() {
                    model.current_fact(k)
                } else {
                    model.historical_fact(k, limit)
                };
                map.insert(k.to_owned(), val.map(str::to_owned));
                Observation::Lookup {
                    status: "complete".to_owned(),
                    reads_used: 1,
                    answer: Some(map),
                    revision: chosen,
                }
            }
            Action::VerifyRepeated {
                key,
                expect_val,
                max_reads,
            } => {
                if max_reads == 0 {
                    return Observation::Verify {
                        status: "unresolved".to_owned(),
                        answer: None,
                        reads_used: 0,
                    };
                }
                let k = KEYS[key];
                let actual = model.current_fact(k);
                let first_ok = actual == Some(VALS[expect_val]);
                // Second claim repeats the same key (`exists: true`) — must reuse the 1 probe.
                let all_ok = first_ok && actual.is_some();
                Observation::Verify {
                    status: "verified".to_owned(),
                    answer: Some(all_ok),
                    reads_used: 1,
                }
            }
            Action::ReadFact { key, budget } => {
                let k = KEYS[key];
                match model.current_fact(k) {
                    None => Observation::ReadFact {
                        status: "absent".to_owned(),
                        text: None,
                    },
                    Some(text) if text.chars().count() <= budget => Observation::ReadFact {
                        status: "present".to_owned(),
                        text: Some(text.to_owned()),
                    },
                    Some(_) => Observation::ReadFact {
                        status: "abstain".to_owned(),
                        text: None,
                    },
                }
            }
        }
    }

    fn apply(app: &mut App, action: Action) -> Result<Observation, Failure> {
        match action {
            Action::PutFact { key, val, idem } => {
                let res = app.store.fact(KEYS[key], VALS[val], idem.map(|i| IDEMS[i]));
                match res {
                    Ok(v) => Ok(Observation::FactAdmitted {
                        seq: v["seq"].as_i64().unwrap(),
                        duplicate: v["duplicate"].as_bool().unwrap(),
                    }),
                    Err(e) if e.class == ErrorClass::Conflict => Ok(Observation::Conflict),
                    Err(e) => Err(Failure::assert("put_fact", e.to_string())),
                }
            }
            Action::PutNote { val } => {
                let v = checked(
                    "put_note",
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
            Action::Revise { seq, val } => match app.store.revise(seq as i64, VALS[val]) {
                Ok(v) => Ok(Observation::Edited {
                    changed: v["changed"].as_bool().unwrap(),
                }),
                Err(e) if e.class == ErrorClass::Invalid => Ok(Observation::ReviseRedactedRejected),
                Err(e) => Err(Failure::assert("revise", e.to_string())),
            },
            Action::Redact { seq } => {
                let v = checked("redact", app.store.redact(seq as i64))?;
                Ok(Observation::Edited {
                    changed: v["changed"].as_bool().unwrap(),
                })
            }
            Action::LookupLatest { k0, k1, max_reads } => {
                let keys = vec![KEYS[k0].to_owned(), KEYS[k1].to_owned()];
                let v = checked("lookup_latest", app.store.lookup(&keys, max_reads, None))?;
                let rev = v["revision"].as_i64().unwrap();
                app.saved_pins.push(rev);
                let answer = v["answer"].as_object().map(|obj| {
                    obj.iter()
                        .map(|(k, val)| (k.clone(), val.as_str().map(str::to_owned)))
                        .collect()
                });
                Ok(Observation::Lookup {
                    status: v["status"].as_str().unwrap().to_owned(),
                    reads_used: v["reads_used"].as_u64().unwrap() as usize,
                    answer,
                    revision: rev,
                })
            }
            Action::LookupPinned { pin_idx, key } => {
                let pin = app.saved_pins[pin_idx];
                match app.store.lookup(&[KEYS[key].to_owned()], 1, Some(pin)) {
                    Ok(v) => {
                        let answer = v["answer"].as_object().map(|obj| {
                            obj.iter()
                                .map(|(k, val)| (k.clone(), val.as_str().map(str::to_owned)))
                                .collect()
                        });
                        Ok(Observation::Lookup {
                            status: v["status"].as_str().unwrap().to_owned(),
                            reads_used: v["reads_used"].as_u64().unwrap() as usize,
                            answer,
                            revision: v["revision"].as_i64().unwrap(),
                        })
                    }
                    Err(e) if e.class == ErrorClass::StaleRevision => Ok(Observation::StalePin),
                    Err(e) => Err(Failure::assert("lookup_pinned", e.to_string())),
                }
            }
            Action::VerifyRepeated {
                key,
                expect_val,
                max_reads,
            } => {
                let claims = vec![
                    Claim::Equals {
                        key: KEYS[key].to_owned(),
                        equals: VALS[expect_val].to_owned(),
                    },
                    Claim::Exists {
                        key: KEYS[key].to_owned(),
                        exists: true,
                    },
                ];
                let v = checked("verify", app.store.verify(&claims, max_reads, None))?;
                Ok(Observation::Verify {
                    status: v["status"].as_str().unwrap().to_owned(),
                    answer: v["answer"].as_bool(),
                    reads_used: v["reads_used"].as_u64().unwrap() as usize,
                })
            }
            Action::ReadFact { key, budget } => {
                let v = checked("read_fact", app.store.read_fact(KEYS[key], budget))?;
                Ok(Observation::ReadFact {
                    status: v["status"].as_str().unwrap().to_owned(),
                    text: v["text"].as_str().map(str::to_owned),
                })
            }
        }
    }
}
