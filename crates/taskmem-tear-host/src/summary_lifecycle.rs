use crate::lifecycle::{Lifecycle, checked, generated};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use taskmem::{
    domain::{ErrorClass, EventKind},
    service::Store,
    storage::events::Note,
};
use taskmem_core::dyadic::{DyadicBlock, plan_nap_tasks};
use tear_host::{Choice, Failure, g};

pub struct SummaryLifecycle;

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Action {
    AddNote { tag: u8 },
    NapMerge { stale_digest: bool },
    ReviseLeaf { seq: usize, tag: u8 },
    RedactLeaf { seq: usize },
    ForgetSummary { idx: usize },
    ZoomRange { lo: usize, hi: usize },
}

#[derive(Default, Serialize)]
pub struct Model {
    texts: Vec<String>,
    redacted: Vec<bool>,
    summaries: BTreeSet<(u64, u64)>,
}

impl Model {
    fn next_task(&self) -> Option<DyadicBlock> {
        let existing: Vec<DyadicBlock> = self
            .summaries
            .iter()
            .map(|&(lo, hi)| DyadicBlock { lo, hi })
            .collect();
        plan_nap_tasks(self.texts.len() as u64, &existing, 1)
            .into_iter()
            .next()
    }
}

pub struct App {
    store: Store,
}

impl Default for App {
    fn default() -> Self {
        Self {
            store: Store::open_memory("tear-summary").expect("open in-memory store"),
        }
    }
}

#[derive(Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Observation {
    Added { seq: usize },
    NoPending,
    Merged { lo: u64, hi: u64 },
    StaleDigestRejected,
    Edited { changed: bool, invalidated: usize },
    ReviseRedactedRejected,
    Forgot { removed: usize },
    Zoomed { leaf: bool, item_count: usize },
    ZoomInvalid,
}

impl Lifecycle for SummaryLifecycle {
    const ID: &str = "summary_lifecycle";
    const DESCRIPTION: &str =
        "Verify dyadic nap/merge scheduling, digest checks, zoom spans, and ancestor invalidation";
    type Action = Action;
    type Model = Model;
    type App = App;
    type Observation = Observation;

    fn choices(model: &Model) -> Vec<Choice<Action>> {
        let mut choices = vec![
            generated("add_note", [("tag", g::int(0, 7))]).weight(5),
            generated("nap_merge", [("stale_digest", g::boolean())]).weight(5),
        ];
        if !model.texts.is_empty() {
            let max_seq = model.texts.len() as i64 - 1;
            choices.push(
                generated(
                    "revise_leaf",
                    [("seq", g::int(0, max_seq)), ("tag", g::int(0, 7))],
                )
                .weight(2),
            );
            choices.push(generated("redact_leaf", [("seq", g::int(0, max_seq))]).weight(1));
            choices.push(
                generated(
                    "zoom_range",
                    [("lo", g::int(0, max_seq)), ("hi", g::int(0, max_seq))],
                )
                .weight(3),
            );
        }
        if !model.summaries.is_empty() {
            let max_idx = model.summaries.len() as i64 - 1;
            choices.push(generated("forget_summary", [("idx", g::int(0, max_idx))]).weight(2));
        }
        choices
    }

    fn advance(model: &mut Model, action: Action) -> Observation {
        match action {
            Action::AddNote { tag } => {
                let seq = model.texts.len();
                model.texts.push(format!("note-{seq}-t{tag}"));
                model.redacted.push(false);
                Observation::Added { seq }
            }
            Action::NapMerge { stale_digest } => {
                let Some(task) = model.next_task() else {
                    return Observation::NoPending;
                };
                if stale_digest {
                    return Observation::StaleDigestRejected;
                }
                model.summaries.retain(|&(lo, hi)| {
                    !(lo <= task.lo && hi >= task.hi && (lo != task.lo || hi != task.hi))
                });
                model.summaries.insert((task.lo, task.hi));
                Observation::Merged {
                    lo: task.lo,
                    hi: task.hi,
                }
            }
            Action::ReviseLeaf { seq, tag } => {
                let next_text = format!("revised-{seq}-t{tag}");
                if model.redacted[seq] {
                    return Observation::ReviseRedactedRejected;
                }
                if model.texts[seq] == next_text {
                    return Observation::Edited {
                        changed: false,
                        invalidated: 0,
                    };
                }
                model.texts[seq] = next_text;
                let s = seq as u64;
                let before = model.summaries.len();
                model.summaries.retain(|&(lo, hi)| !(lo <= s && hi >= s));
                Observation::Edited {
                    changed: true,
                    invalidated: before - model.summaries.len(),
                }
            }
            Action::RedactLeaf { seq } => {
                if model.redacted[seq] {
                    return Observation::Edited {
                        changed: false,
                        invalidated: 0,
                    };
                }
                model.redacted[seq] = true;
                model.texts[seq] = "[redacted by user]".to_owned();
                let s = seq as u64;
                let before = model.summaries.len();
                model.summaries.retain(|&(lo, hi)| !(lo <= s && hi >= s));
                Observation::Edited {
                    changed: true,
                    invalidated: before - model.summaries.len(),
                }
            }
            Action::ForgetSummary { idx } => {
                let &(tlo, thi) = model.summaries.iter().nth(idx).unwrap();
                let before = model.summaries.len();
                model
                    .summaries
                    .retain(|&(lo, hi)| !(lo <= tlo && hi >= thi));
                Observation::Forgot {
                    removed: before - model.summaries.len(),
                }
            }
            Action::ZoomRange { lo, hi } => {
                let latest = model.texts.len() as i64 - 1;
                let (lo_i, hi_i) = (lo as i64, hi as i64);
                let is_dyadic = taskmem_scalar::dyadic_aligned_block(lo_i, hi_i);
                match taskmem_scalar::zoom_span_kind(lo_i, hi_i, latest, is_dyadic) {
                    taskmem_scalar::ZOOM_LEAF => Observation::Zoomed {
                        leaf: true,
                        item_count: 1,
                    },
                    taskmem_scalar::ZOOM_DYADIC => Observation::Zoomed {
                        leaf: false,
                        item_count: 2,
                    },
                    taskmem_scalar::ZOOM_SPAN => Observation::Zoomed {
                        leaf: false,
                        item_count: hi - lo + 1,
                    },
                    _ => Observation::ZoomInvalid,
                }
            }
        }
    }

    fn apply(app: &mut App, action: Action) -> Result<Observation, Failure> {
        match action {
            Action::AddNote { tag } => {
                let count = checked("stats", app.store.stats())?["source_count"]
                    .as_u64()
                    .unwrap() as usize;
                let v = checked(
                    "add_note",
                    app.store.note(&Note {
                        text: format!("note-{count}-t{tag}"),
                        key: None,
                        kind: EventKind::Note,
                        idempotency_key: None,
                        source: None,
                        tags: vec![],
                        pin: false,
                        event_time: None,
                    }),
                )?;
                Ok(Observation::Added {
                    seq: v["seq"].as_u64().unwrap() as usize,
                })
            }
            Action::NapMerge { stale_digest } => {
                let nap = checked("nap", app.store.nap(1))?;
                let tasks = nap["tasks"].as_array().unwrap();
                let Some(task) = tasks.first() else {
                    return Ok(Observation::NoPending);
                };
                let lo = task["lo"].as_i64().unwrap();
                let hi = task["hi"].as_i64().unwrap();
                let digest = task["expected_digest"].as_str().unwrap();
                if stale_digest {
                    let bad = "0".repeat(64);
                    match app.store.merge(lo, hi, "stale", Some(&bad)) {
                        Err(e) if e.class == ErrorClass::Conflict => {
                            return Ok(Observation::StaleDigestRejected);
                        }
                        other => {
                            return Err(Failure::assert(
                                "stale_digest",
                                format!("expected conflict, got {other:?}"),
                            ));
                        }
                    }
                }
                checked(
                    "merge",
                    app.store
                        .merge(lo, hi, &format!("summary {lo}..{hi}"), Some(digest)),
                )?;
                Ok(Observation::Merged {
                    lo: lo as u64,
                    hi: hi as u64,
                })
            }
            Action::ReviseLeaf { seq, tag } => {
                match app
                    .store
                    .revise(seq as i64, &format!("revised-{seq}-t{tag}"))
                {
                    Ok(v) => Ok(Observation::Edited {
                        changed: v["changed"].as_bool().unwrap(),
                        invalidated: v["summaries_invalidated"].as_u64().unwrap() as usize,
                    }),
                    Err(e) if e.class == ErrorClass::Invalid => {
                        Ok(Observation::ReviseRedactedRejected)
                    }
                    Err(e) => Err(Failure::assert("revise", e.to_string())),
                }
            }
            Action::RedactLeaf { seq } => {
                let v = checked("redact", app.store.redact(seq as i64))?;
                Ok(Observation::Edited {
                    changed: v["changed"].as_bool().unwrap(),
                    invalidated: v["summaries_invalidated"].as_u64().unwrap() as usize,
                })
            }
            Action::ForgetSummary { idx } => {
                let mut rows: Vec<(i64, i64)> = {
                    let conn = app.store.raw_conn();
                    let mut stmt = checked(
                        "list summaries",
                        conn.prepare("SELECT lo, hi FROM summaries ORDER BY lo ASC, hi ASC"),
                    )?;
                    let iter = checked(
                        "query summaries",
                        stmt.query_map([], |r| Ok((r.get::<_, i64>(0)?, r.get::<_, i64>(1)?))),
                    )?;
                    iter.collect::<Result<Vec<_>, _>>()
                        .map_err(|e| Failure::assert("collect summaries", e.to_string()))?
                };
                rows.sort();
                let (lo, hi) = rows[idx];
                let v = checked("forget_summary", app.store.forget_summary(lo, hi))?;
                if v["source_records_deleted"].as_u64() != Some(0) {
                    return Err(Failure::assert(
                        "forget_summary",
                        "forget_summary deleted source records",
                    ));
                }
                Ok(Observation::Forgot {
                    removed: v["removed"].as_u64().unwrap() as usize,
                })
            }
            Action::ZoomRange { lo, hi } => match app.store.zoom(lo as i64, Some(hi as i64)) {
                Ok(v) => Ok(Observation::Zoomed {
                    leaf: v["leaf"].as_bool().unwrap(),
                    item_count: v["items"].as_array().unwrap().len(),
                }),
                Err(e) if e.class == ErrorClass::Invalid => Ok(Observation::ZoomInvalid),
                Err(e) => Err(Failure::assert("zoom", e.to_string())),
            },
        }
    }
}
