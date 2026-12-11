use crate::lifecycle::{Lifecycle, checked, generated};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taskmem::{
    domain::{ErrorClass, EventKind},
    service::{Store, StoreConfig},
    storage::events::Note,
};
use taskmem_core::demand::select_retrieval_mode;
use tear_host::{Choice, Failure, g};

pub struct WakeDemandLifecycle;

const KEYS: [&str; 4] = ["fact_a", "fact_b", "fact_c", "fact_d"];
const TOPICS: [&str; 4] = [
    "quartz crystal resonance calibration",
    "cobalt alloy thermal expansion",
    "basalt magma chamber pressure",
    "obsidian fracture velocity",
];
const BUDGETS: [usize; 5] = [120, 499, 500, 1_200, 3_000];

fn fixed_clock() -> f64 {
    1_700_000_000.0
}

fn mode_name(m: usize) -> &'static str {
    match m {
        0 => "hybrid",
        1 => "lexical",
        2 => "metric",
        _ => unreachable!(),
    }
}

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Action {
    PutFact {
        key: usize,
        large: bool,
    },
    PutNote {
        topic: usize,
        pin: bool,
    },
    Wake {
        budget_idx: usize,
        query: Option<usize>,
    },
    LearnRecall {
        query: usize,
        target_seq: usize,
    },
    AutoRecall {
        query: usize,
    },
}

#[derive(Default, Serialize)]
pub struct Model {
    event_count: usize,
    active_facts: BTreeMap<String, (i64, bool)>,
    superseded_seqs: BTreeSet<usize>,
    has_ordinary_note: bool,
    /// Sliding 32-element miss history count recorded from `learn_recall`.
    feedback_count: usize,
}

pub struct App {
    store: Store,
    obs_seq: usize,
    /// Mirror of exact `(hybrid, lexical, metric)` misses returned by each `learn_recall` call (last 32).
    recorded_misses: Vec<[u64; 3]>,
}

impl Default for App {
    fn default() -> Self {
        Self {
            store: Store::open_with_clock(StoreConfig::new(":memory:", "tear-wake"), fixed_clock)
                .expect("open in-memory store"),
            obs_seq: 0,
            recorded_misses: Vec::new(),
        }
    }
}

#[derive(Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Observation {
    Admitted {
        seq: i64,
    },
    WakeChecked {
        within_budget: bool,
        priority_within_cap: bool,
        cold_start_hybrid: bool,
    },
    Learned {
        observations: usize,
        matches_verified_selector: bool,
    },
    SupersededTargetRejected,
    AutoRecalled {
        observations: usize,
        matches_verified_selector: bool,
    },
}

impl Lifecycle for WakeDemandLifecycle {
    const ID: &str = "wake_demand_lifecycle";
    const DESCRIPTION: &str = "Verify wake budget bounds, 35% priority reservation cap, and cold-start/optimal demand mode selection";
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
                    ("large", g::boolean()),
                ],
            )
            .weight(3),
            generated(
                "put_note",
                [
                    ("topic", g::int(0, TOPICS.len() as i64 - 1)),
                    ("pin", g::boolean()),
                ],
            )
            .weight(4),
            generated(
                "wake",
                [
                    ("budget_idx", g::int(0, BUDGETS.len() as i64 - 1)),
                    ("query", g::option(g::int(0, TOPICS.len() as i64 - 1))),
                ],
            )
            .weight(4),
            generated(
                "auto_recall",
                [("query", g::int(0, TOPICS.len() as i64 - 1))],
            )
            .weight(3),
        ];
        if model.event_count > 0 {
            let max_seq = model.event_count as i64 - 1;
            choices.push(
                generated(
                    "learn_recall",
                    [
                        ("query", g::int(0, TOPICS.len() as i64 - 1)),
                        ("target_seq", g::int(0, max_seq)),
                    ],
                )
                .weight(4),
            );
        }
        choices
    }

    fn advance(model: &mut Model, action: Action) -> Observation {
        match action {
            Action::PutFact { key, large } => {
                let k = KEYS[key].to_owned();
                if let Some(&(prev_seq, prev_large)) = model.active_facts.get(&k) {
                    if prev_large == large {
                        return Observation::Admitted { seq: prev_seq };
                    }
                    model.superseded_seqs.insert(prev_seq as usize);
                }
                let seq = model.event_count as i64;
                model.event_count += 1;
                model.active_facts.insert(k, (seq, large));
                Observation::Admitted { seq }
            }
            Action::PutNote { pin, .. } => {
                let seq = model.event_count as i64;
                model.event_count += 1;
                if !pin {
                    model.has_ordinary_note = true;
                }
                Observation::Admitted { seq }
            }
            Action::Wake { .. } => Observation::WakeChecked {
                within_budget: true,
                priority_within_cap: true,
                cold_start_hybrid: model.feedback_count < 5,
            },
            Action::LearnRecall { target_seq, .. } => {
                if model.superseded_seqs.contains(&target_seq) {
                    return Observation::SupersededTargetRejected;
                }
                model.feedback_count = (model.feedback_count + 1).min(32);
                Observation::Learned {
                    observations: model.feedback_count,
                    matches_verified_selector: true,
                }
            }
            Action::AutoRecall { .. } => Observation::AutoRecalled {
                observations: model.feedback_count,
                matches_verified_selector: true,
            },
        }
    }

    fn apply(app: &mut App, action: Action) -> Result<Observation, Failure> {
        match action {
            Action::PutFact { key, large } => {
                let val = if large {
                    format!("{} {}", KEYS[key], "x".repeat(520))
                } else {
                    format!("short-{}", KEYS[key])
                };
                let v = checked("put_fact", app.store.fact(KEYS[key], &val, None))?;
                Ok(Observation::Admitted {
                    seq: v["seq"].as_i64().unwrap(),
                })
            }
            Action::PutNote { topic, pin } => {
                let v = checked(
                    "put_note",
                    app.store.note(&Note {
                        text: format!("note about {}", TOPICS[topic]),
                        key: None,
                        kind: EventKind::Note,
                        idempotency_key: None,
                        source: None,
                        tags: vec![],
                        pin,
                        event_time: None,
                    }),
                )?;
                Ok(Observation::Admitted {
                    seq: v["seq"].as_i64().unwrap(),
                })
            }
            Action::Wake { budget_idx, query } => {
                let budget = BUDGETS[budget_idx];
                let q = query.map(|i| TOPICS[i]);
                let v = checked("wake", app.store.wake(budget, q))?;
                let chars = v["chars"].as_u64().unwrap() as usize;
                let text_chars = v["text"].as_str().unwrap().chars().count();
                let within_budget = chars <= budget && chars == text_chars;

                // Check priority items fit within the Anneal-proven priority cap when reservation applies.
                let has_ordinary = app
                    .store
                    .raw_conn()
                    .query_row(
                        "SELECT EXISTS(SELECT 1 FROM events WHERE kind NOT IN ('fact','redacted') AND NOT pinned)",
                        [],
                        |r| r.get::<_, bool>(0),
                    )
                    .unwrap_or(false);
                let reserve = budget >= 500 && (q.is_some() || has_ordinary);
                let cap = taskmem_scalar::wake_priority_cap(budget as u64, reserve, false) as usize;
                let mut priority_body_chars = 0usize;
                for item in v["items"].as_array().unwrap() {
                    let is_prio = item["kind"] == "fact" || item["pin"] == true;
                    if is_prio {
                        priority_body_chars += item["text"].as_str().unwrap_or("").chars().count();
                    }
                }
                let priority_within_cap = priority_body_chars <= cap;

                let sel_mode = v["retrieval"]["selection"]["mode"]
                    .as_str()
                    .unwrap_or("hybrid");
                let cold_start_hybrid = if app.recorded_misses.len() < 5 {
                    sel_mode == "hybrid"
                } else {
                    false
                };
                Ok(Observation::WakeChecked {
                    within_budget,
                    priority_within_cap,
                    cold_start_hybrid,
                })
            }
            Action::LearnRecall { query, target_seq } => {
                app.obs_seq += 1;
                let obs_id = format!("obs-{}", app.obs_seq);
                let v = match app.store.learn_recall(
                    TOPICS[query],
                    target_seq as i64,
                    &obs_id,
                    4,
                    2_000,
                    false,
                ) {
                    Ok(v) => v,
                    Err(e) if e.class == ErrorClass::Invalid => {
                        return Ok(Observation::SupersededTargetRejected);
                    }
                    Err(e) => return Err(Failure::assert("learn_recall", e.to_string())),
                };
                let m = &v["observation_misses"];
                app.recorded_misses.push([
                    m["hybrid"].as_u64().unwrap(),
                    m["lexical"].as_u64().unwrap(),
                    m["metric"].as_u64().unwrap(),
                ]);
                if app.recorded_misses.len() > 32 {
                    app.recorded_misses.remove(0);
                }
                let expected_mode = expected_mode_from(&app.recorded_misses);
                let actual_mode = v["selection"]["mode"].as_str().unwrap();
                let observations = v["selection"]["observations"].as_u64().unwrap() as usize;
                Ok(Observation::Learned {
                    observations,
                    matches_verified_selector: actual_mode == expected_mode,
                })
            }
            Action::AutoRecall { query } => {
                let v = checked(
                    "auto_recall",
                    app.store.recall(TOPICS[query], 4, 2_000, "auto", false),
                )?;
                let expected_mode = expected_mode_from(&app.recorded_misses);
                let actual_mode = v["retrieval"]["selection"]["mode"].as_str().unwrap();
                let observations = v["retrieval"]["selection"]["observations"]
                    .as_u64()
                    .unwrap() as usize;
                Ok(Observation::AutoRecalled {
                    observations,
                    matches_verified_selector: actual_mode == expected_mode,
                })
            }
        }
    }
}

fn expected_mode_from(window: &[[u64; 3]]) -> &'static str {
    let mut totals = [0u128; 3];
    for row in window {
        totals[0] += row[0] as u128;
        totals[1] += row[1] as u128;
        totals[2] += row[2] as u128;
    }
    let m = select_retrieval_mode(&totals, window.len());
    mode_name(m)
}
