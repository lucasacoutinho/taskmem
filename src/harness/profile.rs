//! Scoped agent profile: the host-attributed permission and preference reducer.
//!
//! This is a direct port of the Lean definitions in `ScopedProfile.lean`,
//! `ScopedInterpretation.lean` and `ProfileBridge.lean` (the Python 0.3 `scoped.evaluate`
//! engine). Only a direct, host-attributed user turn can change the profile. Standing
//! authority distinguishes `unspecified` from `denied`. Every turn is journaled in
//! `profile_turns` and replayed idempotently by `(owner, conversation, turn_id)`.

use crate::{
    domain::{StoreError, StoreResult},
    features::digest::{canonical_json, json_digest},
    storage::events::{self, ProfileTurn},
};
use rusqlite::{Connection, Transaction, TransactionBehavior};
use serde_json::{Map, Value, json};
use std::collections::{HashMap, HashSet};

/// Longest accepted turn text, in Unicode scalar values.
pub const MAX_TEXT: usize = 64_000;
const MAX_NAME: usize = 512;
const MAX_ID: usize = 200;

// ---------------------------------------------------------------------------------------------
// Model

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Action {
    Commit,
    Push,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Default)]
pub enum Authority {
    #[default]
    Unspecified,
    Granted,
    Denied,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Scope {
    General,
    Project(String),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Style {
    EarlyReturns,
    Nested,
    Named(String),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Check {
    ErrorPaths,
    Migrations,
    Named(String),
}

/// A durable profile event.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Event {
    Permission {
        repo: String,
        action: Action,
        status: Authority,
    },
    SetStyle {
        scope: Scope,
        value: Option<Style>,
    },
    AddReview {
        scope: Scope,
        check: Check,
    },
}

/// A preference awaiting a scope answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Setting {
    Style(Style),
    Review(Check),
}

impl Setting {
    fn event(&self, scope: Scope) -> Event {
        match self {
            Self::Style(v) => Event::SetStyle {
                scope,
                value: Some(v.clone()),
            },
            Self::Review(c) => Event::AddReview {
                scope,
                check: c.clone(),
            },
        }
    }
}

/// The scope question saved between turns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pending {
    pub repo: String,
    pub setting: Setting,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Intent {
    Request,
    Permit,
    Prohibit,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Effect {
    Remember(Event),
    /// A one-change effect; never journaled.
    Current {
        intent: Intent,
        repo: String,
        action: Action,
        change: String,
    },
}

/// Why an instruction needs clarification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Question {
    Scope,
    Repository,
    Action,
    Change,
    Duration,
    Denied,
    Wording,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Decision {
    Accepted(Vec<Effect>),
    Clarify(Question),
    ChooseScope(String, Setting),
    Reported,
}

impl Decision {
    fn authorizes_once(&self, repo: &str, action: Action, change: &str) -> bool {
        let Self::Accepted(effects) = self else {
            return false;
        };
        let has = |intent| {
            effects.iter().any(|e| {
                matches!(e, Effect::Current { intent: i, repo: r, action: a, change: c }
                    if *i == intent && r == repo && *a == action && c == change)
            })
        };
        (has(Intent::Request) || has(Intent::Permit)) && !has(Intent::Prohibit)
    }

    /// Events this decision journals.
    pub fn durable(&self) -> Vec<Event> {
        match self {
            Self::Accepted(effects) => effects
                .iter()
                .filter_map(|e| match e {
                    Effect::Remember(event) => Some(event.clone()),
                    Effect::Current { .. } => None,
                })
                .collect(),
            _ => Vec::new(),
        }
    }

    fn pending(&self) -> Option<Pending> {
        match self {
            Self::ChooseScope(repo, setting) => Some(Pending {
                repo: repo.clone(),
                setting: setting.clone(),
            }),
            _ => None,
        }
    }
}

/// Effective settings after replaying events.
#[derive(Clone, Debug, Default)]
pub struct Profile {
    authority: HashMap<(String, Action), Authority>,
    style: HashMap<Scope, Option<Style>>,
    checks: HashSet<(Scope, Check)>,
}

impl Profile {
    pub fn replay<'a>(events: impl IntoIterator<Item = &'a Event>) -> Self {
        let mut p = Self::default();
        for e in events {
            p.apply(e);
        }
        p
    }

    pub fn apply(&mut self, event: &Event) {
        match event {
            Event::Permission {
                repo,
                action,
                status,
            } => {
                self.authority.insert((repo.clone(), *action), *status);
            }
            Event::SetStyle { scope, value } => {
                self.style.insert(scope.clone(), value.clone());
            }
            Event::AddReview { scope, check } => {
                self.checks.insert((scope.clone(), check.clone()));
            }
        }
    }

    pub fn authority(&self, repo: &str, action: Action) -> Authority {
        self.authority
            .get(&(repo.to_owned(), action))
            .copied()
            .unwrap_or_default()
    }

    pub fn effective_style(&self, repo: &str) -> Option<&Style> {
        self.style
            .get(&Scope::Project(repo.to_owned()))
            .and_then(Option::as_ref)
            .or_else(|| self.style.get(&Scope::General).and_then(Option::as_ref))
    }

    pub fn review(&self, repo: &str, check: &Check) -> bool {
        self.checks.contains(&(Scope::General, check.clone()))
            || self
                .checks
                .contains(&(Scope::Project(repo.to_owned()), check.clone()))
    }

    fn apply_decision(&mut self, d: &Decision) {
        for e in d.durable() {
            self.apply(&e);
        }
    }
}

// ---------------------------------------------------------------------------------------------
// JSON encoding (Lean derived ToJson/FromJson)

fn repo_json(name: &str) -> Value {
    json!({"name": name})
}

fn action_json(a: Action) -> Value {
    json!(match a {
        Action::Commit => "commit",
        Action::Push => "push",
    })
}

fn authority_json(a: Authority) -> Value {
    json!(match a {
        Authority::Unspecified => "unspecified",
        Authority::Granted => "granted",
        Authority::Denied => "denied",
    })
}

fn scope_json(s: &Scope) -> Value {
    match s {
        Scope::General => json!("general"),
        Scope::Project(r) => json!({"project": {"repo": repo_json(r)}}),
    }
}

fn style_json(s: &Style) -> Value {
    match s {
        Style::EarlyReturns => json!("earlyReturns"),
        Style::Nested => json!("nested"),
        Style::Named(t) => json!({"named": {"term": t}}),
    }
}

fn check_json(c: &Check) -> Value {
    match c {
        Check::ErrorPaths => json!("errorPaths"),
        Check::Migrations => json!("migrations"),
        Check::Named(t) => json!({"named": {"term": t}}),
    }
}

pub fn event_json(e: &Event) -> Value {
    match e {
        Event::Permission {
            repo,
            action,
            status,
        } => json!({"permission": {
            "repo": repo_json(repo), "action": action_json(*action), "status": authority_json(*status)
        }}),
        Event::SetStyle { scope, value } => json!({"setStyle": {
            "scope": scope_json(scope), "value": value.as_ref().map(style_json)
        }}),
        Event::AddReview { scope, check } => json!({"addReview": {
            "scope": scope_json(scope), "check": check_json(check)
        }}),
    }
}

fn setting_json(s: &Setting) -> Value {
    match s {
        Setting::Style(v) => json!({"style": {"value": style_json(v)}}),
        Setting::Review(c) => json!({"review": {"check": check_json(c)}}),
    }
}

pub fn pending_json(p: &Pending) -> Value {
    json!({"repo": repo_json(&p.repo), "setting": setting_json(&p.setting)})
}

fn question_text(q: Question) -> &'static str {
    match q {
        Question::Scope => "scope",
        Question::Repository => "repository",
        Question::Action => "action",
        Question::Change => "change",
        Question::Duration => "duration",
        Question::Denied => "denied",
        Question::Wording => "wording",
    }
}

/// A JSON value that does not encode the expected profile term.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed;

type Decoded<T> = Result<T, Malformed>;

fn field<'a>(v: &'a Value, key: &str) -> Decoded<&'a Value> {
    v.as_object().and_then(|o| o.get(key)).ok_or(Malformed)
}

/// The single `{tag: body}` member of an object constructor.
fn tagged(v: &Value) -> Decoded<(&str, &Value)> {
    let obj = v.as_object().ok_or(Malformed)?;
    let mut it = obj.iter();
    match (it.next(), it.next()) {
        (Some((k, body)), None) => Ok((k.as_str(), body)),
        _ => Err(Malformed),
    }
}

fn string_of(v: &Value) -> Decoded<String> {
    v.as_str().map(str::to_owned).ok_or(Malformed)
}

fn repo_of(v: &Value) -> Decoded<String> {
    string_of(field(v, "name")?)
}

fn action_of(v: &Value) -> Decoded<Action> {
    match v.as_str() {
        Some("commit") => Ok(Action::Commit),
        Some("push") => Ok(Action::Push),
        _ => Err(Malformed),
    }
}

fn authority_of(v: &Value) -> Decoded<Authority> {
    match v.as_str() {
        Some("unspecified") => Ok(Authority::Unspecified),
        Some("granted") => Ok(Authority::Granted),
        Some("denied") => Ok(Authority::Denied),
        _ => Err(Malformed),
    }
}

fn scope_of(v: &Value) -> Decoded<Scope> {
    if v.as_str() == Some("general") {
        return Ok(Scope::General);
    }
    match tagged(v)? {
        ("project", body) => Ok(Scope::Project(repo_of(field(body, "repo")?)?)),
        _ => Err(Malformed),
    }
}

fn style_of(v: &Value) -> Decoded<Style> {
    match v.as_str() {
        Some("earlyReturns") => return Ok(Style::EarlyReturns),
        Some("nested") => return Ok(Style::Nested),
        Some(_) => return Err(Malformed),
        None => {}
    }
    match tagged(v)? {
        ("named", body) => Ok(Style::Named(string_of(field(body, "term")?)?)),
        _ => Err(Malformed),
    }
}

fn check_of(v: &Value) -> Decoded<Check> {
    match v.as_str() {
        Some("errorPaths") => return Ok(Check::ErrorPaths),
        Some("migrations") => return Ok(Check::Migrations),
        Some(_) => return Err(Malformed),
        None => {}
    }
    match tagged(v)? {
        ("named", body) => Ok(Check::Named(string_of(field(body, "term")?)?)),
        _ => Err(Malformed),
    }
}

pub fn event_of(v: &Value) -> Decoded<Event> {
    match tagged(v)? {
        ("permission", b) => Ok(Event::Permission {
            repo: repo_of(field(b, "repo")?)?,
            action: action_of(field(b, "action")?)?,
            status: authority_of(field(b, "status")?)?,
        }),
        ("setStyle", b) => {
            let value = field(b, "value")?;
            Ok(Event::SetStyle {
                scope: scope_of(field(b, "scope")?)?,
                value: if value.is_null() {
                    None
                } else {
                    Some(style_of(value)?)
                },
            })
        }
        ("addReview", b) => Ok(Event::AddReview {
            scope: scope_of(field(b, "scope")?)?,
            check: check_of(field(b, "check")?)?,
        }),
        _ => Err(Malformed),
    }
}

fn setting_of(v: &Value) -> Decoded<Setting> {
    match tagged(v)? {
        ("style", b) => Ok(Setting::Style(style_of(field(b, "value")?)?)),
        ("review", b) => Ok(Setting::Review(check_of(field(b, "check")?)?)),
        _ => Err(Malformed),
    }
}

pub fn pending_of(v: &Value) -> Decoded<Pending> {
    Ok(Pending {
        repo: repo_of(field(v, "repo")?)?,
        setting: setting_of(field(v, "setting")?)?,
    })
}

fn style_text(s: &Style) -> &str {
    match s {
        Style::EarlyReturns => "early returns",
        Style::Nested => "nested conditionals",
        Style::Named(t) => t,
    }
}

fn check_text(c: &Check) -> &str {
    match c {
        Check::ErrorPaths => "error paths",
        Check::Migrations => "migrations",
        Check::Named(t) => t,
    }
}

/// The repository view: standing authority, effective style and review checks.
pub fn view(p: &Profile, events: &[Event], repo: &str) -> Value {
    let mut checks: Vec<&Check> = Vec::new();
    for e in events {
        if let Event::AddReview { check, .. } = e
            && !checks.contains(&check)
        {
            checks.push(check);
        }
    }
    let review: Vec<&str> = checks
        .into_iter()
        .filter(|c| p.review(repo, c))
        .map(check_text)
        .collect();
    json!({
        "repository": repo,
        "commit": authority_json(p.authority(repo, Action::Commit)),
        "push": authority_json(p.authority(repo, Action::Push)),
        "style": p.effective_style(repo).map(style_text),
        "review_checks": review,
    })
}

fn describe(d: &Decision) -> Value {
    match d {
        Decision::Accepted(effects) => {
            let current: Vec<Value> = effects
                .iter()
                .filter_map(|e| match e {
                    Effect::Current {
                        intent,
                        repo,
                        action,
                        change,
                    } => Some(json!({
                        "intent": match intent {
                            Intent::Request => "request",
                            Intent::Permit => "permit",
                            Intent::Prohibit => "prohibit",
                        },
                        "repository": repo,
                        "action": action_json(*action),
                        "change": change,
                        "authorized": d.authorizes_once(repo, *action, change),
                    })),
                    Effect::Remember(_) => None,
                })
                .collect();
            let remembered: Vec<Value> = d.durable().iter().map(event_json).collect();
            json!({"kind": "accepted", "remembered": remembered, "current": current})
        }
        Decision::ChooseScope(repo, _) => json!({
            "kind": "choose_scope",
            "repository": repo,
            "question": format!("Only in {repo}, or in all your projects?"),
        }),
        Decision::Clarify(q) => json!({"kind": "clarify", "reason": question_text(*q)}),
        Decision::Reported => json!({"kind": "reported"}),
    }
}

// ---------------------------------------------------------------------------------------------
// Controlled-English interpretation

/// Caller-supplied context for one turn.
#[derive(Clone, Debug, Default)]
pub struct Context {
    pub current: String,
    pub repositories: Vec<String>,
    pub change: Option<String>,
    /// Host-attributed direct user turn.
    pub direct: bool,
    pub style_terms: Vec<String>,
    pub review_terms: Vec<String>,
}

type Words = Vec<String>;
type Parsed<T> = Result<T, Question>;
type Plan = Vec<Effect>;

fn ascii_lower(s: &str) -> String {
    s.chars().map(|c| c.to_ascii_lowercase()).collect()
}

fn is(words: &[String], phrase: &[&str]) -> bool {
    words.len() == phrase.len() && words.iter().zip(phrase).all(|(w, p)| w == p)
}

fn strip<'a>(words: &'a [String], phrase: &[&str]) -> Option<&'a [String]> {
    (words.len() >= phrase.len() && words.iter().zip(phrase).all(|(w, p)| w == p))
        .then(|| &words[phrase.len()..])
}

fn repo_named(c: &Context, word: &str) -> Parsed<String> {
    let mut seen: Vec<&String> = Vec::new();
    for r in std::iter::once(&c.current).chain(&c.repositories) {
        if !seen.contains(&r) {
            seen.push(r);
        }
    }
    let mut matches = seen.into_iter().filter(|r| ascii_lower(r) == word);
    match (matches.next(), matches.next()) {
        (Some(r), None) => Ok(r.clone()),
        _ => Err(Question::Repository),
    }
}

const PREPOSITIONS: [&str; 5] = ["in", "at", "on", "to", "for"];
const KINDS: [&str; 3] = ["repository", "repo", "project"];

fn scope_words(c: &Context, ws: &[String]) -> Parsed<Scope> {
    const HERE: [&[&str]; 4] = [
        &["here"],
        &["in", "this", "project"],
        &["in", "this", "repo"],
        &["in", "this", "repository"],
    ];
    const GENERAL: [&[&str]; 6] = [
        &["in", "all", "my", "projects"],
        &["across", "all", "my", "projects"],
        &["in", "every", "project"],
        &["in", "every", "code", "review"],
        &["in", "all", "repositories"],
        &["globally"],
    ];
    if HERE.iter().any(|p| is(ws, p)) {
        return Ok(Scope::Project(c.current.clone()));
    }
    if GENERAL.iter().any(|p| is(ws, p)) {
        return Ok(Scope::General);
    }
    match ws {
        [prep, kind, name] => {
            if !PREPOSITIONS.contains(&prep.as_str()) || !KINDS.contains(&kind.as_str()) {
                return Err(Question::Wording);
            }
            Ok(Scope::Project(repo_named(c, name)?))
        }
        [prep, name] => {
            if !PREPOSITIONS.contains(&prep.as_str()) {
                return Err(Question::Wording);
            }
            Ok(Scope::Project(repo_named(c, name)?))
        }
        _ => Err(Question::Wording),
    }
}

fn after_phrase<'w, T: Clone>(
    entries: &[(Words, T)],
    words: &'w [String],
) -> Option<(T, &'w [String])> {
    entries.iter().find_map(|(phrase, v)| {
        (phrase.len() <= words.len() && words[..phrase.len()] == phrase[..])
            .then(|| (v.clone(), &words[phrase.len()..]))
    })
}

fn phrase(words: &[&str]) -> Words {
    words.iter().map(|w| (*w).to_owned()).collect()
}

fn vocabulary<T: Clone>(
    builtins: Vec<(Words, T)>,
    terms: &[String],
    named: impl Fn(String) -> T,
) -> Vec<(Words, T)> {
    let mut custom = Vec::new();
    for t in terms {
        let lower = ascii_lower(t);
        let ws: Words = lower
            .split(' ')
            .filter(|w| !w.is_empty())
            .map(str::to_owned)
            .collect();
        if ws.is_empty() || builtins.iter().any(|(p, _)| *p == ws) {
            continue;
        }
        let joined = ws.join(" ");
        custom.push((ws, named(joined)));
    }
    let mut all = builtins;
    all.extend(custom);
    all.sort_by_key(|b| std::cmp::Reverse(b.0.len()));
    all
}

fn styles(c: &Context) -> Vec<(Words, Style)> {
    vocabulary(
        vec![
            (phrase(&["early", "returns"]), Style::EarlyReturns),
            (phrase(&["nested", "conditionals"]), Style::Nested),
        ],
        &c.style_terms,
        Style::Named,
    )
}

fn checks(c: &Context) -> Vec<(Words, Check)> {
    vocabulary(
        vec![
            (phrase(&["error", "paths"]), Check::ErrorPaths),
            (phrase(&["the", "error", "paths"]), Check::ErrorPaths),
            (phrase(&["migrations"]), Check::Migrations),
        ],
        &c.review_terms,
        Check::Named,
    )
}

fn actions() -> Vec<(Words, Vec<Action>)> {
    vec![
        (
            phrase(&["commit", "and", "push"]),
            vec![Action::Commit, Action::Push],
        ),
        (
            phrase(&["push", "and", "commit"]),
            vec![Action::Push, Action::Commit],
        ),
        (phrase(&["commit"]), vec![Action::Commit]),
        (phrase(&["push"]), vec![Action::Push]),
    ]
}

fn setting(c: &Context, preset: Option<&Scope>, suffix: &[String], value: Setting) -> Parsed<Plan> {
    let plan = |s: Scope| vec![Effect::Remember(value.event(s))];
    match (preset, suffix.is_empty()) {
        (Some(s), true) => Ok(plan(s.clone())),
        // Both readings must agree; they never do for a nonempty profile event.
        (None, true) => {
            let general = plan(Scope::General);
            if general == plan(Scope::Project(c.current.clone())) {
                Ok(general)
            } else {
                Err(Question::Scope)
            }
        }
        (None, false) => Ok(plan(scope_words(c, suffix)?)),
        (Some(s), false) => {
            if scope_words(c, suffix)? == *s {
                Ok(plan(s.clone()))
            } else {
                Err(Question::Scope)
            }
        }
    }
}

fn repo_scope(c: &Context, preset: Option<&Scope>, suffix: &[String]) -> Parsed<String> {
    let scope = match (preset, suffix.is_empty()) {
        (Some(s), true) => s.clone(),
        (None, true) => return Err(Question::Repository),
        (None, false) => scope_words(c, suffix)?,
        (Some(_), false) => return Err(Question::Scope),
    };
    match scope {
        Scope::Project(r) => Ok(r),
        Scope::General => Err(Question::Repository),
    }
}

fn git_clause(
    c: &Context,
    preset: Option<&Scope>,
    authority: Option<Authority>,
    words: &[String],
    duration_unclear: bool,
) -> Parsed<Plan> {
    let Some((ops, rest)) = after_phrase(&actions(), words) else {
        return Err(Question::Wording);
    };
    let current_scope: Option<&[String]> = if let Some(tail) = strip(rest, &["this", "change"]) {
        Some(tail)
    } else if rest.len() >= 3 && is(&rest[rest.len() - 3..], &["for", "this", "change"]) {
        Some(&rest[..rest.len() - 3])
    } else {
        None
    };
    match current_scope {
        Some(tail) => {
            let r = if tail.is_empty() && preset.is_none() {
                c.current.clone()
            } else {
                repo_scope(c, preset, tail)?
            };
            let Some(id) = &c.change else {
                return Err(Question::Change);
            };
            if r != c.current || id.is_empty() {
                return Err(Question::Change);
            }
            let intent = match authority {
                Some(Authority::Denied) => Intent::Prohibit,
                Some(Authority::Granted) => Intent::Permit,
                _ => Intent::Request,
            };
            Ok(ops
                .into_iter()
                .map(|action| Effect::Current {
                    intent,
                    repo: r.clone(),
                    action,
                    change: id.clone(),
                })
                .collect())
        }
        None => {
            if duration_unclear {
                return Err(Question::Duration);
            }
            let Some(auth) = authority else {
                return Err(Question::Change);
            };
            let suffix = match rest.first() {
                Some(w) if w == "code" => &rest[1..],
                _ => rest,
            };
            let scope_suffix: Words = match suffix {
                [only, prep, tail @ ..] if only == "only" => {
                    std::iter::once(prep).chain(tail).cloned().collect()
                }
                ws => ws.to_vec(),
            };
            let r = repo_scope(c, preset, &scope_suffix)?;
            Ok(ops
                .into_iter()
                .map(|action| {
                    Effect::Remember(Event::Permission {
                        repo: r.clone(),
                        action,
                        status: auth,
                    })
                })
                .collect())
        }
    }
}

fn clause(c: &Context, preset: Option<&Scope>, words: &[String]) -> Parsed<Plan> {
    if let Some(rest) = strip(words, &["i", "generally", "prefer"]) {
        if preset.is_some_and(|s| *s != Scope::General) {
            return Err(Question::Scope);
        }
        let (v, tail) = after_phrase(&styles(c), rest).ok_or(Question::Wording)?;
        return setting(c, Some(&Scope::General), tail, Setting::Style(v));
    }
    if let Some(rest) = strip(words, &["i", "prefer"]).or_else(|| strip(words, &["use"])) {
        let (v, tail) = after_phrase(&styles(c), rest).ok_or(Question::Wording)?;
        return setting(c, preset, tail, Setting::Style(v));
    }
    if let Some(rest) = strip(words, &["clear", "the", "style", "override"]) {
        let r = repo_scope(c, preset, rest)?;
        return Ok(vec![Effect::Remember(Event::SetStyle {
            scope: Scope::Project(r),
            value: None,
        })]);
    }
    if let Some(rest) = strip(words, &["check"]) {
        let (v, tail) = after_phrase(&checks(c), rest).ok_or(Question::Wording)?;
        return setting(c, preset, tail, Setting::Review(v));
    }
    if let Some(rest) = strip(words, &["you", "may", "not"]).or_else(|| strip(words, &["never"])) {
        return git_clause(c, preset, Some(Authority::Denied), rest, false);
    }
    if let Some(rest) = strip(words, &["do", "not"]).or_else(|| strip(words, &["don't"])) {
        return git_clause(c, preset, Some(Authority::Denied), rest, true);
    }
    if let Some(rest) = strip(words, &["you", "may"])
        .or_else(|| strip(words, &["i", "authorize", "you", "to"]))
        .or_else(|| strip(words, &["i", "allow", "my", "agents", "to"]))
    {
        return git_clause(c, preset, Some(Authority::Granted), rest, false);
    }
    if is(words, &["finish", "up"]) {
        return Err(Question::Action);
    }
    git_clause(c, preset, None, words, false)
}

fn sentence(c: &Context, words: &[String]) -> Parsed<Plan> {
    match words.iter().position(|w| w == ",") {
        None => clause(c, None, words),
        Some(i) => {
            let scope = scope_words(c, &words[..i])?;
            clause(c, Some(&scope), &words[i + 1..])
        }
    }
}

/// Split a turn into sentences of words. Only ASCII letters are lowered and only space, tab,
/// CR and LF separate words, matching the Lean definitions.
pub fn sentences(text: &str) -> Vec<Words> {
    let normalized: String = text
        .chars()
        .map(|ch| match ch {
            ' ' | '\t' | '\r' | '\n' => ' ',
            other => other.to_ascii_lowercase(),
        })
        .collect();
    let spaced = normalized.replace(',', " , ");
    let mut finished = Vec::new();
    let mut current: Words = Vec::new();
    for w in spaced.split(' ').filter(|w| !w.is_empty()) {
        if let Some(last) = w.strip_suffix('.') {
            if !last.is_empty() {
                current.push(last.to_owned());
            }
            finished.push(std::mem::take(&mut current));
        } else {
            current.push(w.to_owned());
        }
    }
    if !current.is_empty() {
        finished.push(current);
    }
    finished
}

fn conflicts(before: &Profile, after: &Profile, effects: &[Effect], e: &Effect) -> bool {
    match e {
        Effect::Remember(Event::Permission {
            repo,
            action,
            status: Authority::Granted,
        }) => effects.contains(&Effect::Remember(Event::Permission {
            repo: repo.clone(),
            action: *action,
            status: Authority::Denied,
        })),
        Effect::Current {
            intent: Intent::Request | Intent::Permit,
            repo,
            action,
            change,
        } => {
            before.authority(repo, *action) == Authority::Denied
                || after.authority(repo, *action) == Authority::Denied
                || effects.contains(&Effect::Current {
                    intent: Intent::Prohibit,
                    repo: repo.clone(),
                    action: *action,
                    change: change.clone(),
                })
        }
        _ => false,
    }
}

fn introduces_report(ws: &[String]) -> bool {
    const PREFIXES: [&[&str]; 8] = [
        &["let's", "say"],
        &["suppose"],
        &["for", "example", ","],
        &["i", "was", "told"],
        &["i", "allowed", "my", "agents", "to"],
        &["i", "haven't", "authorized"],
        &["i", "have", "not", "authorized"],
        &["i", "didn't", "deny"],
    ];
    PREFIXES.iter().any(|p| strip(ws, p).is_some())
}

fn unresolved_scope(c: &Context, parts: &[Words]) -> Decision {
    let [ws] = parts else {
        return Decision::Clarify(Question::Scope);
    };
    let Ok(plan) = clause(c, Some(&Scope::General), ws) else {
        return Decision::Clarify(Question::Scope);
    };
    let [Effect::Remember(event)] = plan.as_slice() else {
        return Decision::Clarify(Question::Scope);
    };
    let value = match event {
        Event::SetStyle {
            scope: Scope::General,
            value: Some(v),
        } => Setting::Style(v.clone()),
        Event::AddReview {
            scope: Scope::General,
            check,
        } => Setting::Review(check.clone()),
        _ => return Decision::Clarify(Question::Scope),
    };
    let here = Scope::Project(c.current.clone());
    if let Ok(local) = clause(c, Some(&here), ws)
        && local == vec![Effect::Remember(value.event(here))]
    {
        return Decision::ChooseScope(c.current.clone(), value);
    }
    Decision::Clarify(Question::Scope)
}

/// Interpret a complete turn atomically.
pub fn interpret_text(c: &Context, p: &Profile, text: &str) -> Decision {
    if !c.direct {
        return Decision::Reported;
    }
    let parts = sentences(text);
    let Some(first) = parts.first() else {
        return Decision::Clarify(Question::Wording);
    };
    if introduces_report(first) {
        return Decision::Reported;
    }
    let mut effects = Vec::new();
    for words in &parts {
        match sentence(c, words) {
            Ok(plan) => effects.extend(plan),
            Err(Question::Scope) => return unresolved_scope(c, &parts),
            Err(why) => return Decision::Clarify(why),
        }
    }
    let mut after = p.clone();
    for e in &effects {
        if let Effect::Remember(event) = e {
            after.apply(event);
        }
    }
    if effects.iter().any(|e| conflicts(p, &after, &effects, e)) {
        return Decision::Clarify(Question::Denied);
    }
    Decision::Accepted(effects)
}

/// Interpret a turn that may answer the previous scope question.
pub fn next_turn(c: &Context, p: &Profile, previous: &Decision, text: &str) -> Decision {
    if c.direct
        && let Decision::ChooseScope(repo, value) = previous
        && let [words] = sentences(text).as_slice()
    {
        let ws: &[String] = match words.first() {
            Some(w) if w == "only" => &words[1..],
            _ => words,
        };
        if is(ws, &["all", "my", "projects"]) || is(ws, &["globally"]) {
            return Decision::Accepted(vec![Effect::Remember(value.event(Scope::General))]);
        }
        if let Ok(s) = scope_words(c, ws) {
            if s == Scope::General || s == Scope::Project(repo.clone()) {
                return Decision::Accepted(vec![Effect::Remember(value.event(s))]);
            }
            return Decision::ChooseScope(repo.clone(), value.clone());
        }
    }
    interpret_text(c, p, text)
}

/// Result of one reducer evaluation.
#[derive(Clone, Debug)]
pub struct Evaluation {
    pub decision: Decision,
    pub events: Vec<Event>,
    pub pending: Option<Pending>,
    pub response: Value,
}

/// Evaluate one turn against a replayed journal (the Lean `respond` with text).
pub fn evaluate(
    context: &Context,
    history: &[Event],
    pending: Option<&Pending>,
    text: &str,
) -> Evaluation {
    let profile = Profile::replay(history);
    let previous = match pending {
        Some(p) => Decision::ChooseScope(p.repo.clone(), p.setting.clone()),
        None => Decision::Reported,
    };
    let decision = next_turn(context, &profile, &previous, text);
    let durable = decision.durable();
    let saved = decision.pending();
    let mut after = profile;
    after.apply_decision(&decision);
    let mut all = history.to_vec();
    all.extend(durable.iter().cloned());
    let response = json!({
        "decision": describe(&decision),
        "pending": saved.as_ref().map(pending_json),
        "events": durable.iter().map(event_json).collect::<Vec<_>>(),
        "profile": view(&after, &all, &context.current),
    });
    Evaluation {
        decision,
        events: durable,
        pending: saved,
        response,
    }
}

/// The JSON protocol of the Lean `profile` executable: one request object in, one response out.
/// Returns `None` for a request the engine would reject.
pub fn respond(request: &Value) -> Option<Value> {
    let obj = request.as_object()?;
    let strings = |key: &str| -> Option<Vec<String>> {
        obj.get(key)?
            .as_array()?
            .iter()
            .map(|v| v.as_str().map(str::to_owned))
            .collect()
    };
    let events: Vec<Event> = obj
        .get("events")?
        .as_array()?
        .iter()
        .map(event_of)
        .collect::<Result<_, _>>()
        .ok()?;
    let repository = obj.get("repository")?.as_str()?.to_owned();
    let text = match obj.get("text")? {
        Value::Null => None,
        v => Some(v.as_str()?.to_owned()),
    };
    let pending = match obj.get("pending")? {
        Value::Null => None,
        v => Some(pending_of(v).ok()?),
    };
    let change = match obj.get("change")? {
        Value::Null => None,
        v => Some(v.as_str()?.to_owned()),
    };
    let context = Context {
        current: repository,
        repositories: strings("known")?,
        change,
        direct: obj.get("direct")?.as_bool()?,
        style_terms: strings("styles")?,
        review_terms: strings("checks")?,
    };
    let Some(text) = text else {
        let p = Profile::replay(&events);
        return Some(json!({"profile": view(&p, &events, &context.current)}));
    };
    Some(evaluate(&context, &events, pending.as_ref(), &text).response)
}

// ---------------------------------------------------------------------------------------------
// Journal

/// Where an interpreted turn came from. Only the host can attribute a direct user turn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    Direct,
    Reported,
}

/// Inputs of one host-attributed turn beyond its identity.
#[derive(Clone, Debug)]
pub struct TurnRequest {
    pub repository: String,
    pub text: String,
    pub source: Source,
    pub known: Vec<String>,
    pub change: Option<String>,
    pub styles: Vec<String>,
    pub checks: Vec<String>,
    /// Do not journal a turn that the reducer did not recognize (no pending question).
    pub ignore_unrecognized: bool,
}

impl TurnRequest {
    pub fn new(repository: impl Into<String>, text: impl Into<String>, source: Source) -> Self {
        Self {
            repository: repository.into(),
            text: text.into(),
            source,
            known: Vec::new(),
            change: None,
            styles: Vec::new(),
            checks: Vec::new(),
            ignore_unrecognized: false,
        }
    }
}

pub(crate) fn is_py_space(c: char) -> bool {
    c.is_whitespace() || ('\u{1c}'..='\u{1f}').contains(&c)
}

pub(crate) fn text_arg(value: &str, name: &str, maximum: usize) -> StoreResult<()> {
    if value.chars().all(is_py_space) || value.chars().count() > maximum || value.contains('\0') {
        return Err(StoreError::invalid(format!(
            "{name} must be nonempty text up to {maximum} characters, without NUL"
        )));
    }
    Ok(())
}

fn journal(conn: &Connection, owner: &str) -> StoreResult<(Vec<ProfileTurn>, Vec<Event>)> {
    let turns = events::profile_turns(conn, owner)?;
    let mut history = Vec::new();
    for turn in &turns {
        let Some(raw) = &turn.events else { continue };
        let parsed: Value = serde_json::from_str(raw)
            .map_err(|_| StoreError::record("stored profile journal is not valid JSON"))?;
        let list = parsed
            .as_array()
            .ok_or_else(|| StoreError::record("stored profile journal is not a list"))?;
        for e in list {
            history.push(
                event_of(e)
                    .map_err(|Malformed| StoreError::record("stored profile event is invalid"))?,
            );
        }
    }
    Ok((turns, history))
}

/// Read the effective style, review checks and standing authority for one repository.
pub fn profile(conn: &Connection, owner: &str, repository: &str) -> StoreResult<Value> {
    text_arg(repository, "repository", MAX_NAME)?;
    let (_, history) = journal(conn, owner)?;
    Ok(view(&Profile::replay(&history), &history, repository))
}

/// Interpret a host-attributed user turn with no extra context (the requested convenience
/// form). `host_attributed` marks a direct user turn; anything else is reported text.
pub fn interpret(
    conn: &mut Connection,
    owner: &str,
    conversation: &str,
    turn_id: &str,
    repository: &str,
    text: &str,
    host_attributed: bool,
) -> StoreResult<Value> {
    let source = if host_attributed {
        Source::Direct
    } else {
        Source::Reported
    };
    interpret_turn(
        conn,
        owner,
        conversation,
        turn_id,
        &TurnRequest::new(repository, text, source),
    )
}

/// Interpret a turn in its own immediate write transaction.
pub fn interpret_turn(
    conn: &mut Connection,
    owner: &str,
    conversation: &str,
    turn_id: &str,
    request: &TurnRequest,
) -> StoreResult<Value> {
    validate(conversation, turn_id, request)?;
    let tx = conn.transaction_with_behavior(TransactionBehavior::Immediate)?;
    let result = interpret_in(&tx, owner, conversation, turn_id, request)?;
    tx.commit()?;
    Ok(result)
}

fn validate(conversation: &str, turn_id: &str, request: &TurnRequest) -> StoreResult<()> {
    text_arg(&request.text, "text", MAX_TEXT)?;
    text_arg(&request.repository, "repository", MAX_NAME)?;
    text_arg(conversation, "conversation", MAX_ID)?;
    text_arg(turn_id, "turn_id", MAX_ID)?;
    if let Some(change) = &request.change {
        text_arg(change, "change", MAX_NAME)?;
    }
    for (name, values) in [
        ("known", &request.known),
        ("styles", &request.styles),
        ("checks", &request.checks),
    ] {
        for v in values {
            text_arg(v, name, MAX_NAME)?;
        }
    }
    Ok(())
}

/// The receipt digest: SHA-256 of the canonical request, identical to Python `_digest`.
pub fn request_hash(request: &TurnRequest) -> StoreResult<String> {
    let mut body = Map::new();
    body.insert("repository".into(), json!(request.repository));
    body.insert("text".into(), json!(request.text));
    body.insert("direct".into(), json!(request.source == Source::Direct));
    body.insert("change".into(), json!(request.change));
    body.insert("known".into(), json!(request.known));
    body.insert("styles".into(), json!(request.styles));
    body.insert("checks".into(), json!(request.checks));
    json_digest(&Value::Object(body))
}

/// Interpret a turn inside the caller's write transaction. The caller commits.
pub fn interpret_in(
    tx: &Transaction<'_>,
    owner: &str,
    conversation: &str,
    turn_id: &str,
    request: &TurnRequest,
) -> StoreResult<Value> {
    validate(conversation, turn_id, request)?;
    let digest = request_hash(request)?;
    let (turns, history) = journal(tx, owner)?;
    if let Some(prior) = turns
        .iter()
        .find(|t| t.conversation == conversation && t.turn_id == turn_id)
    {
        if prior.request_hash != digest {
            return Err(StoreError::invalid(
                "turn_id already used for different input",
            ));
        }
        return Ok(json!({"duplicate": true, "decision": {"kind": "duplicate"}}));
    }
    let pending = match turns
        .iter()
        .rev()
        .find(|t| t.conversation == conversation)
        .and_then(|t| t.pending.as_deref())
        .filter(|raw| !raw.is_empty())
    {
        None => None,
        Some(raw) => {
            let v: Value = serde_json::from_str(raw)
                .map_err(|_| StoreError::record("stored pending question is not valid JSON"))?;
            if v.is_null() {
                None
            } else {
                Some(pending_of(&v).map_err(|Malformed| {
                    StoreError::record("stored pending question is invalid")
                })?)
            }
        }
    };
    let context = Context {
        current: request.repository.clone(),
        repositories: request.known.clone(),
        change: request.change.clone(),
        direct: request.source == Source::Direct,
        style_terms: request.styles.clone(),
        review_terms: request.checks.clone(),
    };
    let result = evaluate(&context, &history, pending.as_ref(), &request.text);
    let decision = result.response["decision"].clone();
    let view = result.response["profile"].clone();
    let unrecognized = matches!(
        result.decision,
        Decision::Clarify(Question::Wording) | Decision::Reported
    );
    if request.ignore_unrecognized && pending.is_none() && unrecognized {
        return Ok(json!({"duplicate": false, "decision": decision, "profile": view}));
    }
    let events_text = if result.events.is_empty() {
        None
    } else {
        Some(canonical_json(&Value::Array(
            result.events.iter().map(event_json).collect(),
        ))?)
    };
    let pending_text = match &result.pending {
        None => None,
        Some(p) => Some(canonical_json(&pending_json(p))?),
    };
    let stored = events::record_turn(
        tx,
        &ProfileTurn {
            owner: owner.to_owned(),
            conversation: conversation.to_owned(),
            turn_id: turn_id.to_owned(),
            request_hash: digest,
            events: events_text,
            pending: pending_text,
        },
    )?;
    if !stored {
        return Ok(json!({"duplicate": true, "decision": {"kind": "duplicate"}}));
    }
    Ok(json!({"duplicate": false, "decision": decision, "profile": view}))
}
