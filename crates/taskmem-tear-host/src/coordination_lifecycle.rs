use crate::lifecycle::{Lifecycle, checked, generated};
use serde::{Deserialize, Serialize};
use serde_json::json;
use std::{
    cell::Cell,
    collections::{BTreeMap, HashMap},
};
use taskmem::{
    domain::{ErrorClass, EventKind},
    service::{Store, StoreConfig, coordination::Handoff},
    storage::{
        coordination::ChangeQuery,
        events::{FactPrecondition, Note},
    },
};
use tear_host::{Choice, Failure, g};

pub struct CoordinationLifecycle;

const START_SECS: u64 = 1_000;
const SCOPES: [&str; 3] = ["scope/a", "scope/b", "scope/c"];
const HOLDERS: [&str; 3] = ["agent-a", "agent-b", "agent-c"];
const KEYS: [&str; 3] = ["alpha", "beta", "gamma"];
const VALS: [&str; 3] = ["v0", "v1", "v2"];
const IDEMS: [&str; 2] = ["idem-0", "idem-1"];

thread_local! {
    static CLOCK_SECS: Cell<u64> = const { Cell::new(START_SECS) };
}

fn sim_clock() -> f64 {
    CLOCK_SECS.with(Cell::get) as f64
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Action {
    Tick {
        delta_secs: u64,
    },
    Acquire {
        scope: usize,
        holder: usize,
        ttl_secs: u64,
        meta_tag: Option<u8>,
    },
    Renew {
        scope: usize,
        holder: usize,
        epoch: u64,
        ttl_secs: u64,
    },
    Release {
        scope: usize,
        holder: usize,
        epoch: u64,
    },
    LeaseStatus {
        scope: Option<usize>,
        holder: Option<usize>,
        include_expired: bool,
    },
    DropHolder {
        holder: usize,
        handoff_val: Option<usize>,
        idem: Option<usize>,
    },
    PutFactCas {
        key: usize,
        val: usize,
        /// 0 = unconditional, 1 = if_absent, 2 = expected_seq, 3 = expected_seq + expected_revision
        mode: u8,
        expected_seq: u64,
        expected_revision: u64,
        idem: Option<usize>,
    },
    ReviseEvent {
        seq: usize,
        val: usize,
    },
    Changes {
        since_seq: i64,
        key: Option<usize>,
        pointers_only: bool,
        limit: usize,
    },
}

#[derive(Clone, Serialize)]
struct LeaseRecord {
    epoch: u64,
    holder: Option<String>,
    acquired_at_ms: i64,
    expires_at_ms: i64,
    metadata_tag: Option<u8>,
}

#[derive(Clone, Serialize)]
struct ModelEvent {
    seq: i64,
    is_fact: bool,
    key: Option<String>,
    text: String,
    /// Exact admission fingerprint (`None` after an in-place revise rewrites `request_hash`).
    request_fp: Option<String>,
    superseded: bool,
}

#[derive(Serialize)]
pub struct Model {
    now_secs: u64,
    leases: BTreeMap<String, LeaseRecord>,
    events: Vec<ModelEvent>,
    fact_edits: Vec<(i64, i64)>,
    idempotency: HashMap<String, usize>,
    state_version: i64,
}

impl Default for Model {
    fn default() -> Self {
        Self {
            now_secs: START_SECS,
            leases: BTreeMap::new(),
            events: Vec::new(),
            fact_edits: Vec::new(),
            idempotency: HashMap::new(),
            state_version: 0,
        }
    }
}

impl Model {
    fn now_ms(&self) -> i64 {
        (self.now_secs * 1_000) as i64
    }

    fn head_seq(&self) -> i64 {
        self.events.len() as i64 - 1
    }

    fn revision(&self) -> i64 {
        self.head_seq() + self.fact_edits.len() as i64
    }

    fn current_fact(&self, key: &str) -> Option<(i64, i64, &ModelEvent)> {
        let ev = self
            .events
            .iter()
            .rev()
            .find(|e| e.is_fact && !e.superseded && e.key.as_deref() == Some(key))?;
        let val_rev = self
            .fact_edits
            .iter()
            .filter(|&&(_, src)| src == ev.seq)
            .map(|&(rev, _)| rev)
            .max()
            .unwrap_or(ev.seq);
        Some((ev.seq, val_rev, ev))
    }

    fn max_epoch(&self) -> u64 {
        self.leases
            .values()
            .map(|l| l.epoch)
            .max()
            .unwrap_or(0)
            .max(1)
    }
}

pub struct App {
    now_secs: u64,
    store: Store,
}

impl Default for App {
    fn default() -> Self {
        CLOCK_SECS.with(|c| c.set(START_SECS));
        Self {
            now_secs: START_SECS,
            store: Store::open_with_clock(StoreConfig::new(":memory:", "tear-coord"), sim_clock)
                .expect("open in-memory coordination store"),
        }
    }
}

impl App {
    fn sync_clock(&self) {
        CLOCK_SECS.with(|c| c.set(self.now_secs));
    }
}

#[derive(Debug, Deserialize, PartialEq, Serialize)]
pub struct LeaseSummary {
    pub scope: String,
    pub holder: String,
    pub epoch: u64,
    pub expires_at_ms: i64,
    pub expired: bool,
    pub meta_tag: Option<u8>,
}

#[derive(Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Observation {
    Ticked {
        now_ms: i64,
    },
    Acquired {
        acquired: bool,
        extended: bool,
        reclaimed_from: Option<String>,
        holder: String,
        epoch: u64,
        expires_at_ms: i64,
        meta_tag: Option<u8>,
    },
    Renewed {
        epoch: u64,
        expires_at_ms: i64,
    },
    Released {
        released: bool,
        epoch: u64,
    },
    LeaseConflict {
        conflict_type: String,
        current_holder: Option<String>,
        current_epoch: Option<u64>,
    },
    LeaseList {
        leases: Vec<LeaseSummary>,
    },
    Dropped {
        released: Vec<(String, u64)>,
        handoff_seq: Option<i64>,
        handoff_duplicate: Option<bool>,
    },
    FactAdmitted {
        seq: i64,
        duplicate: bool,
    },
    FactPreconditionFailed {
        current_seq: Option<i64>,
        current_revision: Option<i64>,
        current_value: Option<String>,
    },
    IdempotencyConflict,
    Revised {
        changed: bool,
    },
    ChangesPage {
        seqs: Vec<i64>,
        names: Vec<String>,
        next_since_seq: i64,
        head_seq: i64,
        revision: i64,
        state_version: i64,
        has_more: bool,
        truncated: bool,
    },
}

fn meta_tag_from_value(v: &serde_json::Value) -> Option<u8> {
    v.get("tag").and_then(|t| t.as_u64()).map(|n| n as u8)
}

fn precondition(mode: u8, expected_seq: u64, expected_revision: u64) -> Option<FactPrecondition> {
    match mode {
        0 => None,
        1 => Some(FactPrecondition::Absent),
        2 => Some(FactPrecondition::Current {
            seq: expected_seq,
            revision: None,
        }),
        _ => Some(FactPrecondition::Current {
            seq: expected_seq,
            revision: Some(expected_revision),
        }),
    }
}

impl Lifecycle for CoordinationLifecycle {
    const ID: &str = "coordination_lifecycle";
    const DESCRIPTION: &str = "Verify CAS facts, monotonic fenced leases, expiry/reclaim, atomic handoff drop, and change cursor";
    type Action = Action;
    type Model = Model;
    type App = App;
    type Observation = Observation;

    fn choices(model: &Model) -> Vec<Choice<Action>> {
        let max_epoch = (model.max_epoch() + 1) as i64;
        let max_seq = model.events.len() as i64;
        let max_rev = model.revision().max(0) + 2;
        let mut choices = vec![
            generated(
                "tick",
                [(
                    "delta_secs",
                    g::one_of([0i64, 5, 15, 30, 60].map(g::constant)),
                )],
            )
            .weight(4),
            generated(
                "acquire",
                [
                    ("scope", g::int(0, SCOPES.len() as i64 - 1)),
                    ("holder", g::int(0, HOLDERS.len() as i64 - 1)),
                    ("ttl_secs", g::one_of([10i64, 30, 60].map(g::constant))),
                    ("meta_tag", g::option(g::int(0, 3))),
                ],
            )
            .weight(7),
            generated(
                "renew",
                [
                    ("scope", g::int(0, SCOPES.len() as i64 - 1)),
                    ("holder", g::int(0, HOLDERS.len() as i64 - 1)),
                    ("epoch", g::int(1, max_epoch)),
                    ("ttl_secs", g::one_of([10i64, 30].map(g::constant))),
                ],
            )
            .weight(5),
            generated(
                "release",
                [
                    ("scope", g::int(0, SCOPES.len() as i64 - 1)),
                    ("holder", g::int(0, HOLDERS.len() as i64 - 1)),
                    ("epoch", g::int(1, max_epoch)),
                ],
            )
            .weight(5),
            generated(
                "lease_status",
                [
                    ("scope", g::option(g::int(0, SCOPES.len() as i64 - 1))),
                    ("holder", g::option(g::int(0, HOLDERS.len() as i64 - 1))),
                    ("include_expired", g::boolean()),
                ],
            )
            .weight(3),
            generated(
                "drop_holder",
                [
                    ("holder", g::int(0, HOLDERS.len() as i64 - 1)),
                    ("handoff_val", g::option(g::int(0, VALS.len() as i64 - 1))),
                    ("idem", g::option(g::int(0, IDEMS.len() as i64 - 1))),
                ],
            )
            .weight(4),
            generated(
                "put_fact_cas",
                [
                    ("key", g::int(0, KEYS.len() as i64 - 1)),
                    ("val", g::int(0, VALS.len() as i64 - 1)),
                    ("mode", g::int(0, 3)),
                    ("expected_seq", g::int(0, max_seq)),
                    ("expected_revision", g::int(0, max_rev)),
                    ("idem", g::option(g::int(0, IDEMS.len() as i64 - 1))),
                ],
            )
            .weight(7),
            generated(
                "changes",
                [
                    ("since_seq", g::int(-1, max_seq + 2)),
                    ("key", g::option(g::int(0, KEYS.len() as i64 - 1))),
                    ("pointers_only", g::boolean()),
                    ("limit", g::int(1, 5)),
                ],
            )
            .weight(4),
        ];
        if !model.events.is_empty() {
            choices.push(
                generated(
                    "revise_event",
                    [
                        ("seq", g::int(0, model.events.len() as i64 - 1)),
                        ("val", g::int(0, VALS.len() as i64 - 1)),
                    ],
                )
                .weight(3),
            );
        }
        choices
    }

    fn advance(model: &mut Model, action: Action) -> Observation {
        match action {
            Action::Tick { delta_secs } => {
                model.now_secs += delta_secs;
                Observation::Ticked {
                    now_ms: model.now_ms(),
                }
            }
            Action::Acquire {
                scope,
                holder,
                ttl_secs,
                meta_tag,
            } => {
                let scope_name = SCOPES[scope].to_owned();
                let holder_name = HOLDERS[holder].to_owned();
                let now_ms = model.now_ms();
                let expires_at_ms = now_ms + (ttl_secs * 1_000) as i64;
                if let Some(existing) = model.leases.get(&scope_name).cloned()
                    && let Some(cur_holder) = existing.holder.as_deref()
                    && now_ms < existing.expires_at_ms
                {
                    if cur_holder == holder_name {
                        let new_meta = meta_tag.or(existing.metadata_tag);
                        model.leases.insert(
                            scope_name,
                            LeaseRecord {
                                epoch: existing.epoch,
                                holder: Some(holder_name.clone()),
                                acquired_at_ms: existing.acquired_at_ms,
                                expires_at_ms,
                                metadata_tag: new_meta,
                            },
                        );
                        return Observation::Acquired {
                            acquired: true,
                            extended: true,
                            reclaimed_from: None,
                            holder: holder_name,
                            epoch: existing.epoch,
                            expires_at_ms,
                            meta_tag: new_meta,
                        };
                    }
                    return Observation::Acquired {
                        acquired: false,
                        extended: false,
                        reclaimed_from: None,
                        holder: cur_holder.to_owned(),
                        epoch: existing.epoch,
                        expires_at_ms: existing.expires_at_ms,
                        meta_tag: existing.metadata_tag,
                    };
                }
                let prior = model.leases.get(&scope_name);
                let next_epoch = prior.map_or(1, |r| r.epoch + 1);
                let reclaimed_from = prior.and_then(|r| r.holder.clone());
                model.leases.insert(
                    scope_name,
                    LeaseRecord {
                        epoch: next_epoch,
                        holder: Some(holder_name.clone()),
                        acquired_at_ms: now_ms,
                        expires_at_ms,
                        metadata_tag: meta_tag,
                    },
                );
                Observation::Acquired {
                    acquired: true,
                    extended: false,
                    reclaimed_from,
                    holder: holder_name,
                    epoch: next_epoch,
                    expires_at_ms,
                    meta_tag,
                }
            }
            Action::Renew {
                scope,
                holder,
                epoch,
                ttl_secs,
            } => {
                let scope_name = SCOPES[scope];
                let holder_name = HOLDERS[holder];
                let now_ms = model.now_ms();
                let current_info = model
                    .leases
                    .get(scope_name)
                    .and_then(|r| r.holder.as_ref().map(|h| (Some(h.clone()), Some(r.epoch))));
                let Some(record) = model.leases.get_mut(scope_name) else {
                    return Observation::LeaseConflict {
                        conflict_type: "lease_fenced".to_owned(),
                        current_holder: None,
                        current_epoch: None,
                    };
                };
                if record.holder.as_deref() != Some(holder_name) || record.epoch != epoch {
                    let (current_holder, current_epoch) = current_info.unwrap_or((None, None));
                    return Observation::LeaseConflict {
                        conflict_type: "lease_fenced".to_owned(),
                        current_holder,
                        current_epoch,
                    };
                }
                if now_ms >= record.expires_at_ms {
                    return Observation::LeaseConflict {
                        conflict_type: "lease_expired".to_owned(),
                        current_holder: Some(holder_name.to_owned()),
                        current_epoch: Some(record.epoch),
                    };
                }
                record.expires_at_ms = now_ms + (ttl_secs * 1_000) as i64;
                Observation::Renewed {
                    epoch: record.epoch,
                    expires_at_ms: record.expires_at_ms,
                }
            }
            Action::Release {
                scope,
                holder,
                epoch,
            } => {
                let scope_name = SCOPES[scope];
                let holder_name = HOLDERS[holder];
                let Some(record) = model.leases.get_mut(scope_name) else {
                    return Observation::LeaseConflict {
                        conflict_type: "lease_fenced".to_owned(),
                        current_holder: None,
                        current_epoch: None,
                    };
                };
                if record.holder.is_none() && record.epoch == epoch {
                    return Observation::Released {
                        released: false,
                        epoch,
                    };
                }
                if record.holder.as_deref() != Some(holder_name) || record.epoch != epoch {
                    let current_holder = record.holder.clone();
                    let current_epoch = record.holder.as_ref().map(|_| record.epoch);
                    return Observation::LeaseConflict {
                        conflict_type: "lease_fenced".to_owned(),
                        current_holder,
                        current_epoch,
                    };
                }
                record.holder = None;
                record.metadata_tag = None;
                Observation::Released {
                    released: true,
                    epoch,
                }
            }
            Action::LeaseStatus {
                scope,
                holder,
                include_expired,
            } => {
                let now_ms = model.now_ms();
                let filter_scope = scope.map(|i| SCOPES[i]);
                let filter_holder = holder.map(|i| HOLDERS[i]);
                let mut leases = Vec::new();
                for (s, r) in &model.leases {
                    let Some(h) = r.holder.as_deref() else {
                        continue;
                    };
                    if filter_scope.is_some_and(|f| f != s) {
                        continue;
                    }
                    if filter_holder.is_some_and(|f| f != h) {
                        continue;
                    }
                    let expired = r.expires_at_ms <= now_ms;
                    if !include_expired && expired {
                        continue;
                    }
                    leases.push(LeaseSummary {
                        scope: s.clone(),
                        holder: h.to_owned(),
                        epoch: r.epoch,
                        expires_at_ms: r.expires_at_ms,
                        expired,
                        meta_tag: r.metadata_tag,
                    });
                }
                Observation::LeaseList { leases }
            }
            Action::DropHolder {
                holder,
                handoff_val,
                idem,
            } => {
                let holder_name = HOLDERS[holder];
                let idem_key = idem.map(|i| IDEMS[i].to_owned());
                let handoff_text = handoff_val.map(|v| format!("handoff-{}", VALS[v]));
                let fp = handoff_text
                    .as_deref()
                    .map(|t| format!("handoff:{holder_name}:{t}"));
                // Check for idempotency conflict BEFORE mutating any leases (atomic rollback).
                if let (Some(text), Some(ik)) = (&handoff_text, &idem_key)
                    && let Some(&prior_idx) = model.idempotency.get(ik)
                {
                    let _ = text;
                    if model.events[prior_idx].request_fp.as_deref() != fp.as_deref() {
                        return Observation::IdempotencyConflict;
                    }
                }
                let mut released = Vec::new();
                for (scope, record) in &mut model.leases {
                    if record.holder.as_deref() == Some(holder_name) {
                        released.push((scope.clone(), record.epoch));
                        record.holder = None;
                        record.metadata_tag = None;
                    }
                }
                let (handoff_seq, handoff_duplicate) = match handoff_text {
                    None => (None, None),
                    Some(text) => {
                        if let Some(ik) = &idem_key
                            && let Some(&prior_idx) = model.idempotency.get(ik)
                        {
                            (Some(model.events[prior_idx].seq), Some(true))
                        } else {
                            let seq = model.events.len() as i64;
                            model.events.push(ModelEvent {
                                seq,
                                is_fact: false,
                                key: None,
                                text,
                                request_fp: fp,
                                superseded: false,
                            });
                            if let Some(ik) = idem_key {
                                model.idempotency.insert(ik, seq as usize);
                            }
                            model.state_version += 1;
                            (Some(seq), Some(false))
                        }
                    }
                };
                Observation::Dropped {
                    released,
                    handoff_seq,
                    handoff_duplicate,
                }
            }
            Action::PutFactCas {
                key,
                val,
                mode,
                expected_seq,
                expected_revision,
                idem,
            } => {
                let key_name = KEYS[key];
                let val_text = VALS[val];
                let fp = format!("fact:{key_name}:{val_text}");
                let idem_key = idem.map(|i| IDEMS[i].to_owned());
                if let Some(ik) = &idem_key
                    && let Some(&prior_idx) = model.idempotency.get(ik)
                {
                    if model.events[prior_idx].request_fp.as_deref() != Some(fp.as_str()) {
                        return Observation::IdempotencyConflict;
                    }
                    return Observation::FactAdmitted {
                        seq: model.events[prior_idx].seq,
                        duplicate: true,
                    };
                }
                let current = model
                    .current_fact(key_name)
                    .map(|(s, r, e)| (s, r, e.text.clone(), e.request_fp.clone()));
                if let Some(pre) = precondition(mode, expected_seq, expected_revision) {
                    let version = current.as_ref().map(|&(s, r, _, _)| {
                        taskmem_core::coordination::FactVersion {
                            seq: s as u64,
                            revision: r as u64,
                        }
                    });
                    if !pre.holds(version) {
                        return Observation::FactPreconditionFailed {
                            current_seq: current.as_ref().map(|c| c.0),
                            current_revision: current.as_ref().map(|c| c.1),
                            current_value: current.map(|c| c.2),
                        };
                    }
                }
                if idem_key.is_none()
                    && let Some((cur_seq, _, _, Some(ref cur_fp))) = current
                    && cur_fp == &fp
                {
                    return Observation::FactAdmitted {
                        seq: cur_seq,
                        duplicate: true,
                    };
                }
                if let Some((cur_seq, _, _, _)) = current {
                    model.events[cur_seq as usize].superseded = true;
                }
                let seq = model.events.len() as i64;
                model.events.push(ModelEvent {
                    seq,
                    is_fact: true,
                    key: Some(key_name.to_owned()),
                    text: val_text.to_owned(),
                    request_fp: Some(fp),
                    superseded: false,
                });
                if let Some(ik) = idem_key {
                    model.idempotency.insert(ik, seq as usize);
                }
                model.state_version += 1;
                Observation::FactAdmitted {
                    seq,
                    duplicate: false,
                }
            }
            Action::ReviseEvent { seq, val } => {
                let next_text = format!("revised-{}", VALS[val]);
                let ev = &model.events[seq];
                if ev.text == next_text {
                    return Observation::Revised { changed: false };
                }
                let is_fact = ev.is_fact;
                if is_fact {
                    let count = model.fact_edits.len() as i64 + 1;
                    let edit_rev = model.head_seq() + count;
                    model.fact_edits.push((edit_rev, seq as i64));
                }
                model.events[seq].text = next_text;
                model.events[seq].request_fp = None;
                model.state_version += 1;
                Observation::Revised { changed: true }
            }
            Action::Changes {
                since_seq,
                key,
                pointers_only: _,
                limit,
            } => {
                let head_seq = model.head_seq();
                let revision = model.revision();
                let state_version = model.state_version;
                let truncated = since_seq > head_seq;
                let filter_key = key.map(|k| KEYS[k]);
                let mut matched = Vec::new();
                if !truncated {
                    for ev in &model.events {
                        if ev.seq <= since_seq {
                            continue;
                        }
                        if filter_key.is_some_and(|k| ev.key.as_deref() != Some(k)) {
                            continue;
                        }
                        matched.push(ev);
                        if matched.len() > limit {
                            break;
                        }
                    }
                }
                let has_more = matched.len() > limit;
                matched.truncate(limit);
                let next_since_seq = match (has_more, matched.last()) {
                    (true, Some(last)) => last.seq,
                    _ => head_seq,
                };
                let seqs = matched.iter().map(|e| e.seq).collect();
                let names = matched
                    .iter()
                    .map(|e| {
                        if e.key.is_some() {
                            "taskmem.fact.admitted".to_owned()
                        } else {
                            "taskmem.note.admitted".to_owned()
                        }
                    })
                    .collect();
                Observation::ChangesPage {
                    seqs,
                    names,
                    next_since_seq,
                    head_seq,
                    revision,
                    state_version,
                    has_more,
                    truncated,
                }
            }
        }
    }

    fn apply(app: &mut App, action: Action) -> Result<Observation, Failure> {
        match action {
            Action::Tick { delta_secs } => {
                app.now_secs += delta_secs;
                app.sync_clock();
                Ok(Observation::Ticked {
                    now_ms: (app.now_secs * 1_000) as i64,
                })
            }
            Action::Acquire {
                scope,
                holder,
                ttl_secs,
                meta_tag,
            } => {
                app.sync_clock();
                let meta = meta_tag.map(|t| json!({"tag": t}));
                let out = checked(
                    "lease_acquire",
                    app.store.lease_acquire(
                        SCOPES[scope],
                        HOLDERS[holder],
                        ttl_secs as f64,
                        meta.as_ref(),
                    ),
                )?;
                let lease = &out["lease"];
                Ok(Observation::Acquired {
                    acquired: out["acquired"].as_bool().unwrap(),
                    extended: out["extended"].as_bool().unwrap(),
                    reclaimed_from: out["reclaimed_from"].as_str().map(str::to_owned),
                    holder: lease["holder"].as_str().unwrap().to_owned(),
                    epoch: lease["epoch"].as_u64().unwrap(),
                    expires_at_ms: lease["expires_at_ms"].as_i64().unwrap(),
                    meta_tag: meta_tag_from_value(&lease["metadata"]),
                })
            }
            Action::Renew {
                scope,
                holder,
                epoch,
                ttl_secs,
            } => {
                app.sync_clock();
                match app
                    .store
                    .lease_renew(SCOPES[scope], HOLDERS[holder], epoch, ttl_secs as f64)
                {
                    Ok(out) => Ok(Observation::Renewed {
                        epoch: out["lease"]["epoch"].as_u64().unwrap(),
                        expires_at_ms: out["lease"]["expires_at_ms"].as_i64().unwrap(),
                    }),
                    Err(e) if e.class == ErrorClass::Conflict => {
                        let detail = e
                            .detail
                            .ok_or_else(|| Failure::assert("lease_renew", "missing detail"))?;
                        Ok(Observation::LeaseConflict {
                            conflict_type: detail["type"].as_str().unwrap().to_owned(),
                            current_holder: detail["current"]["holder"].as_str().map(str::to_owned),
                            current_epoch: detail["current"]["epoch"].as_u64(),
                        })
                    }
                    Err(e) => Err(Failure::assert("lease_renew", e.to_string())),
                }
            }
            Action::Release {
                scope,
                holder,
                epoch,
            } => {
                app.sync_clock();
                match app
                    .store
                    .lease_release(SCOPES[scope], HOLDERS[holder], epoch)
                {
                    Ok(out) => Ok(Observation::Released {
                        released: out["released"].as_bool().unwrap(),
                        epoch: out["epoch"].as_u64().unwrap(),
                    }),
                    Err(e) if e.class == ErrorClass::Conflict => {
                        let detail = e
                            .detail
                            .ok_or_else(|| Failure::assert("lease_release", "missing detail"))?;
                        Ok(Observation::LeaseConflict {
                            conflict_type: detail["type"].as_str().unwrap().to_owned(),
                            current_holder: detail["current"]["holder"].as_str().map(str::to_owned),
                            current_epoch: detail["current"]["epoch"].as_u64(),
                        })
                    }
                    Err(e) => Err(Failure::assert("lease_release", e.to_string())),
                }
            }
            Action::LeaseStatus {
                scope,
                holder,
                include_expired,
            } => {
                app.sync_clock();
                let out = checked(
                    "lease_status",
                    app.store.lease_status(
                        scope.map(|i| SCOPES[i]),
                        holder.map(|i| HOLDERS[i]),
                        include_expired,
                    ),
                )?;
                let leases = out["leases"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|l| LeaseSummary {
                        scope: l["scope"].as_str().unwrap().to_owned(),
                        holder: l["holder"].as_str().unwrap().to_owned(),
                        epoch: l["epoch"].as_u64().unwrap(),
                        expires_at_ms: l["expires_at_ms"].as_i64().unwrap(),
                        expired: l["expired"].as_bool().unwrap(),
                        meta_tag: meta_tag_from_value(&l["metadata"]),
                    })
                    .collect();
                Ok(Observation::LeaseList { leases })
            }
            Action::DropHolder {
                holder,
                handoff_val,
                idem,
            } => {
                app.sync_clock();
                let handoff = handoff_val.map(|v| Handoff {
                    text: format!("handoff-{}", VALS[v]),
                    idempotency_key: idem.map(|i| IDEMS[i].to_owned()),
                    ..Handoff::default()
                });
                match app.store.drop_leases(HOLDERS[holder], handoff.as_ref()) {
                    Ok(out) => {
                        let released = out["released"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|r| {
                                (
                                    r["scope"].as_str().unwrap().to_owned(),
                                    r["epoch"].as_u64().unwrap(),
                                )
                            })
                            .collect();
                        let (handoff_seq, handoff_duplicate) = if out["handoff"].is_null() {
                            (None, None)
                        } else {
                            (
                                Some(out["handoff"]["seq"].as_i64().unwrap()),
                                Some(out["handoff"]["duplicate"].as_bool().unwrap()),
                            )
                        };
                        Ok(Observation::Dropped {
                            released,
                            handoff_seq,
                            handoff_duplicate,
                        })
                    }
                    Err(e) if e.class == ErrorClass::Conflict && e.detail.is_none() => {
                        Ok(Observation::IdempotencyConflict)
                    }
                    Err(e) => Err(Failure::assert("drop_leases", e.to_string())),
                }
            }
            Action::PutFactCas {
                key,
                val,
                mode,
                expected_seq,
                expected_revision,
                idem,
            } => {
                app.sync_clock();
                let note = Note {
                    text: VALS[val].to_owned(),
                    kind: EventKind::Fact,
                    key: Some(KEYS[key].to_owned()),
                    source: None,
                    tags: vec![],
                    pin: false,
                    event_time: None,
                    idempotency_key: idem.map(|i| IDEMS[i].to_owned()),
                };
                match app
                    .store
                    .note_if(&note, precondition(mode, expected_seq, expected_revision))
                {
                    Ok(out) => Ok(Observation::FactAdmitted {
                        seq: out["seq"].as_i64().unwrap(),
                        duplicate: out["duplicate"].as_bool().unwrap(),
                    }),
                    Err(e) if e.class == ErrorClass::Conflict => match e.detail {
                        Some(detail) if detail["type"] == "fact_precondition_failed" => {
                            Ok(Observation::FactPreconditionFailed {
                                current_seq: detail["current"]["seq"].as_i64(),
                                current_revision: detail["current"]["revision"].as_i64(),
                                current_value: detail["current"]["value"]
                                    .as_str()
                                    .map(str::to_owned),
                            })
                        }
                        None => Ok(Observation::IdempotencyConflict),
                        Some(other) => Err(Failure::assert(
                            "note_if",
                            format!("unexpected detail: {other}"),
                        )),
                    },
                    Err(e) => Err(Failure::assert("note_if", e.to_string())),
                }
            }
            Action::ReviseEvent { seq, val } => {
                app.sync_clock();
                let out = checked(
                    "revise",
                    app.store
                        .revise(seq as i64, &format!("revised-{}", VALS[val])),
                )?;
                Ok(Observation::Revised {
                    changed: out["changed"].as_bool().unwrap(),
                })
            }
            Action::Changes {
                since_seq,
                key,
                pointers_only,
                limit,
            } => {
                app.sync_clock();
                let query = ChangeQuery {
                    since_seq,
                    kinds: vec![],
                    keys: key.map(|k| vec![KEYS[k].to_owned()]).unwrap_or_default(),
                    limit,
                };
                let out = checked("changes", app.store.changes(&query, pointers_only))?;
                let items = out["changes"].as_array().unwrap();
                let seqs = items
                    .iter()
                    .map(|c| c["data"]["seq"].as_i64().unwrap())
                    .collect();
                let names = items
                    .iter()
                    .map(|c| c["name"].as_str().unwrap().to_owned())
                    .collect();
                Ok(Observation::ChangesPage {
                    seqs,
                    names,
                    next_since_seq: out["next_since_seq"].as_i64().unwrap(),
                    head_seq: out["head_seq"].as_i64().unwrap(),
                    revision: out["revision"].as_i64().unwrap(),
                    state_version: out["state_version"].as_i64().unwrap(),
                    has_more: out["has_more"].as_bool().unwrap(),
                    truncated: out["truncated"].as_bool().unwrap(),
                })
            }
        }
    }
}
