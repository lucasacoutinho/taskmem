use crate::lifecycle::{Lifecycle, checked, generated};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use taskmem::{
    domain::ErrorClass,
    harness::profile::{self, Source, TurnRequest},
    service::Store,
};
use tear_host::{Choice, Failure, g};

pub struct ProfileLifecycle;

const OWNER: &str = "tear-owner";
const REPOS: [&str; 2] = ["alpha", "beta"];
const CONVS: [&str; 2] = ["conv-1", "conv-2"];
const ACTIONS: [&str; 2] = ["commit", "push"];
const STYLES: [&str; 2] = ["early returns", "nested conditionals"];
const CHECKS: [&str; 2] = ["error paths", "migrations"];

#[derive(Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Action {
    GrantStanding {
        conv: usize,
        repo: usize,
        action: usize,
        direct: bool,
    },
    DenyStanding {
        conv: usize,
        repo: usize,
        action: usize,
        direct: bool,
    },
    SetStyleUnscoped {
        conv: usize,
        repo: usize,
        style: usize,
        direct: bool,
    },
    ClearStyleOverride {
        conv: usize,
        repo: usize,
        direct: bool,
    },
    AnswerScope {
        conv: usize,
        repo: usize,
        general: bool,
        direct: bool,
    },
    AddReviewCheck {
        conv: usize,
        repo: usize,
        check: usize,
        general: bool,
        direct: bool,
    },
    ReplayTurn {
        idx: usize,
        mutate_text: bool,
    },
    ReadProfile {
        repo: usize,
    },
}

#[derive(Clone, Serialize)]
struct RecordedTurn {
    conv: String,
    turn_id: String,
    repo: String,
    text: String,
    direct: bool,
}

#[derive(Default, Serialize)]
pub struct Model {
    authority: BTreeMap<String, String>,
    project_style: BTreeMap<String, Option<String>>,
    general_style: Option<String>,
    project_checks: BTreeMap<String, BTreeSet<String>>,
    general_checks: BTreeSet<String>,
    pending: BTreeMap<String, (String, String)>,
    turns: Vec<RecordedTurn>,
    turn_seq: usize,
}

impl Model {
    fn next_turn_id(&mut self) -> String {
        self.turn_seq += 1;
        format!("t{}", self.turn_seq)
    }

    fn auth_key(repo: &str, action: &str) -> String {
        format!("{repo}::{action}")
    }

    fn effective_authority(&self, repo: &str, action: &str) -> String {
        self.authority
            .get(&Self::auth_key(repo, action))
            .cloned()
            .unwrap_or_else(|| "unspecified".to_owned())
    }

    fn effective_style(&self, repo: &str) -> Option<String> {
        self.project_style
            .get(repo)
            .and_then(|v| v.clone())
            .or_else(|| self.general_style.clone())
    }

    fn effective_checks(&self, repo: &str) -> BTreeSet<String> {
        let mut out = self.general_checks.clone();
        if let Some(local) = self.project_checks.get(repo) {
            out.extend(local.iter().cloned());
        }
        out
    }

    fn record_turn(&mut self, conv: &str, turn_id: String, repo: &str, text: String, direct: bool) {
        self.turns.push(RecordedTurn {
            conv: conv.to_owned(),
            turn_id,
            repo: repo.to_owned(),
            text,
            direct,
        });
    }
}

pub struct App {
    store: Store,
    turns: Vec<RecordedTurn>,
    turn_seq: usize,
}

impl Default for App {
    fn default() -> Self {
        Self {
            store: Store::open_memory("tear-profile").expect("open in-memory store"),
            turns: Vec::new(),
            turn_seq: 0,
        }
    }
}

impl App {
    fn next_turn_id(&mut self) -> String {
        self.turn_seq += 1;
        format!("t{}", self.turn_seq)
    }
}

#[derive(Debug, Deserialize, PartialEq, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Observation {
    Decision {
        decision_kind: String,
        duplicate: bool,
    },
    ReplayConflict,
    ProfileView {
        commit: String,
        push: String,
        style: Option<String>,
        review_checks: BTreeSet<String>,
    },
}

fn source_of(direct: bool) -> Source {
    if direct {
        Source::Direct
    } else {
        Source::Reported
    }
}

impl Lifecycle for ProfileLifecycle {
    const ID: &str = "profile_lifecycle";
    const DESCRIPTION: &str = "Verify host-attributed profile authority isolation, scope clarification across conversations, and turn replay idempotency";
    type Action = Action;
    type Model = Model;
    type App = App;
    type Observation = Observation;

    fn choices(model: &Model) -> Vec<Choice<Action>> {
        let conv = || ("conv", g::int(0, CONVS.len() as i64 - 1));
        let repo = || ("repo", g::int(0, REPOS.len() as i64 - 1));
        let mut choices = vec![
            generated(
                "grant_standing",
                [
                    conv(),
                    repo(),
                    ("action", g::int(0, ACTIONS.len() as i64 - 1)),
                    ("direct", g::boolean()),
                ],
            )
            .weight(4),
            generated(
                "deny_standing",
                [
                    conv(),
                    repo(),
                    ("action", g::int(0, ACTIONS.len() as i64 - 1)),
                    ("direct", g::boolean()),
                ],
            )
            .weight(4),
            generated(
                "set_style_unscoped",
                [
                    conv(),
                    repo(),
                    ("style", g::int(0, STYLES.len() as i64 - 1)),
                    ("direct", g::boolean()),
                ],
            )
            .weight(3),
            generated(
                "clear_style_override",
                [conv(), repo(), ("direct", g::boolean())],
            )
            .weight(2),
            generated(
                "answer_scope",
                [
                    conv(),
                    repo(),
                    ("general", g::boolean()),
                    ("direct", g::boolean()),
                ],
            )
            .weight(4),
            generated(
                "add_review_check",
                [
                    conv(),
                    repo(),
                    ("check", g::int(0, CHECKS.len() as i64 - 1)),
                    ("general", g::boolean()),
                    ("direct", g::boolean()),
                ],
            )
            .weight(3),
            generated("read_profile", [repo()]).weight(4),
        ];
        if !model.turns.is_empty() {
            let max_idx = model.turns.len() as i64 - 1;
            choices.push(
                generated(
                    "replay_turn",
                    [("idx", g::int(0, max_idx)), ("mutate_text", g::boolean())],
                )
                .weight(3),
            );
        }
        choices
    }

    fn advance(model: &mut Model, action: Action) -> Observation {
        match action {
            Action::GrantStanding {
                conv,
                repo,
                action,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let a = ACTIONS[action];
                let text = format!("you may {a} here.");
                let tid = model.next_turn_id();
                model.record_turn(c, tid, r, text, direct);
                model.pending.remove(c);
                if !direct {
                    return Observation::Decision {
                        decision_kind: "reported".to_owned(),
                        duplicate: false,
                    };
                }
                model
                    .authority
                    .insert(Model::auth_key(r, a), "granted".to_owned());
                Observation::Decision {
                    decision_kind: "accepted".to_owned(),
                    duplicate: false,
                }
            }
            Action::DenyStanding {
                conv,
                repo,
                action,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let a = ACTIONS[action];
                let text = format!("never {a} here.");
                let tid = model.next_turn_id();
                model.record_turn(c, tid, r, text, direct);
                model.pending.remove(c);
                if !direct {
                    return Observation::Decision {
                        decision_kind: "reported".to_owned(),
                        duplicate: false,
                    };
                }
                model
                    .authority
                    .insert(Model::auth_key(r, a), "denied".to_owned());
                Observation::Decision {
                    decision_kind: "accepted".to_owned(),
                    duplicate: false,
                }
            }
            Action::SetStyleUnscoped {
                conv,
                repo,
                style,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let s = STYLES[style];
                let text = format!("use {s}.");
                let tid = model.next_turn_id();
                model.record_turn(c, tid, r, text, direct);
                if !direct {
                    model.pending.remove(c);
                    return Observation::Decision {
                        decision_kind: "reported".to_owned(),
                        duplicate: false,
                    };
                }
                model
                    .pending
                    .insert(c.to_owned(), (r.to_owned(), s.to_owned()));
                Observation::Decision {
                    decision_kind: "choose_scope".to_owned(),
                    duplicate: false,
                }
            }
            Action::ClearStyleOverride { conv, repo, direct } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let text = "clear the style override here.".to_owned();
                let tid = model.next_turn_id();
                model.record_turn(c, tid, r, text, direct);
                model.pending.remove(c);
                if !direct {
                    return Observation::Decision {
                        decision_kind: "reported".to_owned(),
                        duplicate: false,
                    };
                }
                model.project_style.insert(r.to_owned(), None);
                Observation::Decision {
                    decision_kind: "accepted".to_owned(),
                    duplicate: false,
                }
            }
            Action::AnswerScope {
                conv,
                repo,
                general,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let text = if general { "all my projects" } else { "here" }.to_owned();
                let tid = model.next_turn_id();
                model.record_turn(c, tid, r, text, direct);
                if !direct {
                    model.pending.remove(c);
                    return Observation::Decision {
                        decision_kind: "reported".to_owned(),
                        duplicate: false,
                    };
                }
                match model.pending.get(c).cloned() {
                    Some((pending_repo, style)) => {
                        if general {
                            model.general_style = Some(style);
                            model.pending.remove(c);
                            Observation::Decision {
                                decision_kind: "accepted".to_owned(),
                                duplicate: false,
                            }
                        } else if r == pending_repo {
                            model.project_style.insert(pending_repo, Some(style));
                            model.pending.remove(c);
                            Observation::Decision {
                                decision_kind: "accepted".to_owned(),
                                duplicate: false,
                            }
                        } else {
                            // Answering "here" while in a different repo retains the pending choice.
                            Observation::Decision {
                                decision_kind: "choose_scope".to_owned(),
                                duplicate: false,
                            }
                        }
                    }
                    None => Observation::Decision {
                        decision_kind: "clarify".to_owned(),
                        duplicate: false,
                    },
                }
            }
            Action::AddReviewCheck {
                conv,
                repo,
                check,
                general,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let chk = CHECKS[check];
                let scope = if general { "globally" } else { "here" };
                let text = format!("check {chk} {scope}.");
                let tid = model.next_turn_id();
                model.record_turn(c, tid, r, text, direct);
                model.pending.remove(c);
                if !direct {
                    return Observation::Decision {
                        decision_kind: "reported".to_owned(),
                        duplicate: false,
                    };
                }
                if general {
                    model.general_checks.insert(chk.to_owned());
                } else {
                    model
                        .project_checks
                        .entry(r.to_owned())
                        .or_default()
                        .insert(chk.to_owned());
                }
                Observation::Decision {
                    decision_kind: "accepted".to_owned(),
                    duplicate: false,
                }
            }
            Action::ReplayTurn { mutate_text, .. } => {
                if mutate_text {
                    Observation::ReplayConflict
                } else {
                    Observation::Decision {
                        decision_kind: "duplicate".to_owned(),
                        duplicate: true,
                    }
                }
            }
            Action::ReadProfile { repo } => {
                let r = REPOS[repo];
                Observation::ProfileView {
                    commit: model.effective_authority(r, "commit"),
                    push: model.effective_authority(r, "push"),
                    style: model.effective_style(r),
                    review_checks: model.effective_checks(r),
                }
            }
        }
    }

    fn apply(app: &mut App, action: Action) -> Result<Observation, Failure> {
        match action {
            Action::GrantStanding {
                conv,
                repo,
                action,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let text = format!("you may {} here.", ACTIONS[action]);
                let tid = app.next_turn_id();
                let req = TurnRequest::new(r, &text, source_of(direct));
                let v = checked(
                    "grant_standing",
                    profile::interpret_turn(app.store.raw_conn_mut(), OWNER, c, &tid, &req),
                )?;
                app.turns.push(RecordedTurn {
                    conv: c.to_owned(),
                    turn_id: tid,
                    repo: r.to_owned(),
                    text,
                    direct,
                });
                Ok(Observation::Decision {
                    decision_kind: v["decision"]["kind"].as_str().unwrap().to_owned(),
                    duplicate: v["duplicate"].as_bool().unwrap(),
                })
            }
            Action::DenyStanding {
                conv,
                repo,
                action,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let text = format!("never {} here.", ACTIONS[action]);
                let tid = app.next_turn_id();
                let req = TurnRequest::new(r, &text, source_of(direct));
                let v = checked(
                    "deny_standing",
                    profile::interpret_turn(app.store.raw_conn_mut(), OWNER, c, &tid, &req),
                )?;
                app.turns.push(RecordedTurn {
                    conv: c.to_owned(),
                    turn_id: tid,
                    repo: r.to_owned(),
                    text,
                    direct,
                });
                Ok(Observation::Decision {
                    decision_kind: v["decision"]["kind"].as_str().unwrap().to_owned(),
                    duplicate: v["duplicate"].as_bool().unwrap(),
                })
            }
            Action::SetStyleUnscoped {
                conv,
                repo,
                style,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let text = format!("use {}.", STYLES[style]);
                let tid = app.next_turn_id();
                let req = TurnRequest::new(r, &text, source_of(direct));
                let v = checked(
                    "set_style_unscoped",
                    profile::interpret_turn(app.store.raw_conn_mut(), OWNER, c, &tid, &req),
                )?;
                app.turns.push(RecordedTurn {
                    conv: c.to_owned(),
                    turn_id: tid,
                    repo: r.to_owned(),
                    text,
                    direct,
                });
                Ok(Observation::Decision {
                    decision_kind: v["decision"]["kind"].as_str().unwrap().to_owned(),
                    duplicate: v["duplicate"].as_bool().unwrap(),
                })
            }
            Action::ClearStyleOverride { conv, repo, direct } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let text = "clear the style override here.".to_owned();
                let tid = app.next_turn_id();
                let req = TurnRequest::new(r, &text, source_of(direct));
                let v = checked(
                    "clear_style_override",
                    profile::interpret_turn(app.store.raw_conn_mut(), OWNER, c, &tid, &req),
                )?;
                app.turns.push(RecordedTurn {
                    conv: c.to_owned(),
                    turn_id: tid,
                    repo: r.to_owned(),
                    text,
                    direct,
                });
                Ok(Observation::Decision {
                    decision_kind: v["decision"]["kind"].as_str().unwrap().to_owned(),
                    duplicate: v["duplicate"].as_bool().unwrap(),
                })
            }
            Action::AnswerScope {
                conv,
                repo,
                general,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let text = if general { "all my projects" } else { "here" }.to_owned();
                let tid = app.next_turn_id();
                let req = TurnRequest::new(r, &text, source_of(direct));
                let v = checked(
                    "answer_scope",
                    profile::interpret_turn(app.store.raw_conn_mut(), OWNER, c, &tid, &req),
                )?;
                app.turns.push(RecordedTurn {
                    conv: c.to_owned(),
                    turn_id: tid,
                    repo: r.to_owned(),
                    text,
                    direct,
                });
                Ok(Observation::Decision {
                    decision_kind: v["decision"]["kind"].as_str().unwrap().to_owned(),
                    duplicate: v["duplicate"].as_bool().unwrap(),
                })
            }
            Action::AddReviewCheck {
                conv,
                repo,
                check,
                general,
                direct,
            } => {
                let c = CONVS[conv];
                let r = REPOS[repo];
                let scope = if general { "globally" } else { "here" };
                let text = format!("check {} {scope}.", CHECKS[check]);
                let tid = app.next_turn_id();
                let req = TurnRequest::new(r, &text, source_of(direct));
                let v = checked(
                    "add_review_check",
                    profile::interpret_turn(app.store.raw_conn_mut(), OWNER, c, &tid, &req),
                )?;
                app.turns.push(RecordedTurn {
                    conv: c.to_owned(),
                    turn_id: tid,
                    repo: r.to_owned(),
                    text,
                    direct,
                });
                Ok(Observation::Decision {
                    decision_kind: v["decision"]["kind"].as_str().unwrap().to_owned(),
                    duplicate: v["duplicate"].as_bool().unwrap(),
                })
            }
            Action::ReplayTurn { idx, mutate_text } => {
                let prev = app.turns[idx].clone();
                let text = if mutate_text {
                    format!("{} extra", prev.text)
                } else {
                    prev.text
                };
                let req = TurnRequest::new(&prev.repo, &text, source_of(prev.direct));
                match profile::interpret_turn(
                    app.store.raw_conn_mut(),
                    OWNER,
                    &prev.conv,
                    &prev.turn_id,
                    &req,
                ) {
                    Ok(v) => Ok(Observation::Decision {
                        decision_kind: v["decision"]["kind"].as_str().unwrap().to_owned(),
                        duplicate: v["duplicate"].as_bool().unwrap(),
                    }),
                    Err(e) if e.class == ErrorClass::Invalid => Ok(Observation::ReplayConflict),
                    Err(e) => Err(Failure::assert("replay_turn", e.to_string())),
                }
            }
            Action::ReadProfile { repo } => {
                let v = checked(
                    "read_profile",
                    profile::profile(app.store.raw_conn(), OWNER, REPOS[repo]),
                )?;
                let checks = v["review_checks"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|c| c.as_str().unwrap().to_owned())
                    .collect();
                Ok(Observation::ProfileView {
                    commit: v["commit"].as_str().unwrap().to_owned(),
                    push: v["push"].as_str().unwrap().to_owned(),
                    style: v["style"].as_str().map(str::to_owned),
                    review_checks: checks,
                })
            }
        }
    }
}
