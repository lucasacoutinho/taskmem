use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Action {
    Commit,
    Push,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Authority {
    Unspecified,
    Granted,
    Denied,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Scope {
    General,
    Project(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProfileEvent {
    Permission {
        repo: usize,
        action: Action,
        status: Authority,
    },
    SetStyle {
        scope: Scope,
        value: Option<usize>,
    },
    AddReview {
        scope: Scope,
        check: usize,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProfileEffect {
    Remember(ProfileEvent),
    Current {
        repo: usize,
        action: Action,
    },
}

pub open spec fn authority_of(events: Seq<ProfileEvent>, repo: usize, action: Action) -> Authority
    decreases events.len()
{
    if events.len() == 0 {
        Authority::Unspecified
    } else {
        match events.last() {
            ProfileEvent::Permission { repo: r, action: a, status } => {
                if r == repo && a == action {
                    status
                } else {
                    authority_of(events.drop_last(), repo, action)
                }
            }
            _ => authority_of(events.drop_last(), repo, action),
        }
    }
}

pub open spec fn scope_style_of(events: Seq<ProfileEvent>, scope: Scope) -> Option<usize>
    decreases events.len()
{
    if events.len() == 0 {
        None
    } else {
        match events.last() {
            ProfileEvent::SetStyle { scope: s, value } if s == scope => value,
            _ => scope_style_of(events.drop_last(), scope),
        }
    }
}

pub open spec fn effective_style_of(events: Seq<ProfileEvent>, repo: usize) -> Option<usize> {
    match scope_style_of(events, Scope::Project(repo)) {
        Some(v) => Some(v),
        None => scope_style_of(events, Scope::General),
    }
}

pub open spec fn scope_has_review(events: Seq<ProfileEvent>, scope: Scope, check: usize) -> bool
    decreases events.len()
{
    if events.len() == 0 {
        false
    } else {
        match events.last() {
            ProfileEvent::AddReview { scope: s, check: c } if s == scope && c == check => true,
            _ => scope_has_review(events.drop_last(), scope, check),
        }
    }
}

pub open spec fn effective_review_of(events: Seq<ProfileEvent>, repo: usize, check: usize) -> bool {
    scope_has_review(events, Scope::General, check)
        || scope_has_review(events, Scope::Project(repo), check)
}

/// Repository isolation: changing permission in `repo_a` never affects `repo_b != repo_a`.
pub proof fn permission_repo_isolation(
    events: Seq<ProfileEvent>,
    repo_a: usize,
    repo_b: usize,
    action_a: Action,
    action_b: Action,
    status: Authority,
)
    requires repo_a != repo_b
    ensures
        authority_of(
            events.push(ProfileEvent::Permission { repo: repo_a, action: action_a, status }),
            repo_b,
            action_b,
        ) == authority_of(events, repo_b, action_b)
{
    let next = events.push(ProfileEvent::Permission { repo: repo_a, action: action_a, status });
    assert(next.drop_last() =~= events);
}

/// Action separation: granting or denying `Commit` never changes `Push` authority (and vice versa).
pub proof fn permission_action_isolation(
    events: Seq<ProfileEvent>,
    repo: usize,
    action_a: Action,
    action_b: Action,
    status: Authority,
)
    requires action_a != action_b
    ensures
        authority_of(
            events.push(ProfileEvent::Permission { repo, action: action_a, status }),
            repo,
            action_b,
        ) == authority_of(events, repo, action_b)
{
    let next = events.push(ProfileEvent::Permission { repo, action: action_a, status });
    assert(next.drop_last() =~= events);
}

/// Project-scoped style takes precedence over general style; clearing it falls back to general.
pub proof fn style_project_precedence(
    events: Seq<ProfileEvent>,
    repo: usize,
    style: usize,
)
    ensures
        effective_style_of(
            events.push(ProfileEvent::SetStyle { scope: Scope::Project(repo), value: Some(style) }),
            repo,
        ) == Some(style),
        effective_style_of(
            events.push(ProfileEvent::SetStyle { scope: Scope::Project(repo), value: None }),
            repo,
        ) == scope_style_of(events, Scope::General),
{
    let set_proj = events.push(ProfileEvent::SetStyle { scope: Scope::Project(repo), value: Some(style) });
    assert(set_proj.drop_last() =~= events);
    let clear_proj = events.push(ProfileEvent::SetStyle { scope: Scope::Project(repo), value: None });
    assert(clear_proj.drop_last() =~= events);
}

/// Adding a general review check enables it for every repository; a project check is isolated.
pub proof fn review_scoping_laws(
    events: Seq<ProfileEvent>,
    repo_a: usize,
    repo_b: usize,
    check: usize,
)
    requires repo_a != repo_b
    ensures
        effective_review_of(
            events.push(ProfileEvent::AddReview { scope: Scope::General, check }),
            repo_b,
            check,
        ),
        effective_review_of(
            events.push(ProfileEvent::AddReview { scope: Scope::Project(repo_a), check }),
            repo_b,
            check,
        ) == effective_review_of(events, repo_b, check),
{
    let gen = events.push(ProfileEvent::AddReview { scope: Scope::General, check });
    assert(gen.drop_last() =~= events);
    let proj = events.push(ProfileEvent::AddReview { scope: Scope::Project(repo_a), check });
    assert(proj.drop_last() =~= events);
}

/// Computes the standing authority for `(repo, action)` by replaying `events`.
pub fn eval_authority(events: &[ProfileEvent], repo: usize, action: Action) -> (auth: Authority)
    ensures auth == authority_of(events@, repo, action)
{
    let mut auth = Authority::Unspecified;
    let mut i: usize = 0;
    while i < events.len()
        invariant
            i <= events@.len(),
            auth == authority_of(events@.take(i as int), repo, action),
        decreases events.len() - i,
    {
        let ev = events[i];
        let ghost prefix = events@.take(i as int);
        let ghost next = events@.take(i as int + 1);
        assert(next.len() == i + 1);
        assert(next.drop_last() =~= prefix);
        assert(next.last() == ev);
        if let ProfileEvent::Permission { repo: r, action: a, status } = ev {
            if r == repo {
                match (a, action) {
                    (Action::Commit, Action::Commit) | (Action::Push, Action::Push) => {
                        auth = status;
                    }
                    _ => {}
                }
            }
        }
        assert(auth == authority_of(next, repo, action));
        i += 1;
    }
    assert(events@.take(i as int) =~= events@);
    auth
}

/// Computes the effective style for `repo` (project override else general).
pub fn eval_effective_style(events: &[ProfileEvent], repo: usize) -> (style: Option<usize>)
    ensures style == effective_style_of(events@, repo)
{
    let mut general: Option<usize> = None;
    let mut project: Option<usize> = None;
    let mut i: usize = 0;
    while i < events.len()
        invariant
            i <= events@.len(),
            general == scope_style_of(events@.take(i as int), Scope::General),
            project == scope_style_of(events@.take(i as int), Scope::Project(repo)),
        decreases events.len() - i,
    {
        let ev = events[i];
        let ghost prefix = events@.take(i as int);
        let ghost next = events@.take(i as int + 1);
        assert(next.len() == i + 1);
        assert(next.drop_last() =~= prefix);
        assert(next.last() == ev);
        if let ProfileEvent::SetStyle { scope, value } = ev {
            match scope {
                Scope::General => general = value,
                Scope::Project(r) if r == repo => project = value,
                Scope::Project(_) => {}
            }
        }
        assert(general == scope_style_of(next, Scope::General));
        assert(project == scope_style_of(next, Scope::Project(repo)));
        i += 1;
    }
    assert(events@.take(i as int) =~= events@);
    match project {
        Some(v) => Some(v),
        None => general,
    }
}

/// Computes whether `check` applies to `repo` (via General or Project(repo)).
pub fn eval_review(events: &[ProfileEvent], repo: usize, check: usize) -> (enabled: bool)
    ensures enabled == effective_review_of(events@, repo, check)
{
    let mut gen_hit = false;
    let mut proj_hit = false;
    let mut i: usize = 0;
    while i < events.len()
        invariant
            i <= events@.len(),
            gen_hit == scope_has_review(events@.take(i as int), Scope::General, check),
            proj_hit == scope_has_review(events@.take(i as int), Scope::Project(repo), check),
        decreases events.len() - i,
    {
        let ev = events[i];
        let ghost prefix = events@.take(i as int);
        let ghost next = events@.take(i as int + 1);
        assert(next.len() == i + 1);
        assert(next.drop_last() =~= prefix);
        assert(next.last() == ev);
        if let ProfileEvent::AddReview { scope, check: c } = ev {
            if c == check {
                match scope {
                    Scope::General => gen_hit = true,
                    Scope::Project(r) if r == repo => proj_hit = true,
                    Scope::Project(_) => {}
                }
            }
        }
        assert(gen_hit == scope_has_review(next, Scope::General, check));
        assert(proj_hit == scope_has_review(next, Scope::Project(repo), check));
        i += 1;
    }
    assert(events@.take(i as int) =~= events@);
    gen_hit || proj_hit
}

pub open spec fn durable_spec(effects: Seq<ProfileEffect>) -> Seq<ProfileEvent>
    decreases effects.len()
{
    if effects.len() == 0 {
        Seq::empty()
    } else {
        match effects.last() {
            ProfileEffect::Remember(ev) => durable_spec(effects.drop_last()).push(ev),
            ProfileEffect::Current { .. } => durable_spec(effects.drop_last()),
        }
    }
}

/// Filters `effects` to the durable `Remember` events only, excluding one-change `Current` effects.
pub fn filter_durable_events(effects: &[ProfileEffect]) -> (events: Vec<ProfileEvent>)
    ensures events@ == durable_spec(effects@)
{
    let mut out: Vec<ProfileEvent> = Vec::new();
    let mut i: usize = 0;
    while i < effects.len()
        invariant
            i <= effects@.len(),
            out@ == durable_spec(effects@.take(i as int)),
        decreases effects.len() - i,
    {
        let eff = effects[i];
        let ghost prefix = effects@.take(i as int);
        let ghost next = effects@.take(i as int + 1);
        assert(next.len() == i + 1);
        assert(next.drop_last() =~= prefix);
        assert(next.last() == eff);
        if let ProfileEffect::Remember(ev) = eff {
            out.push(ev);
        }
        assert(out@ == durable_spec(next));
        i += 1;
    }
    assert(effects@.take(i as int) =~= effects@);
    out
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn profile_replay_preserves_isolation_and_precedence() {
        let events = [
            ProfileEvent::Permission {
                repo: 1,
                action: Action::Commit,
                status: Authority::Granted,
            },
            ProfileEvent::SetStyle {
                scope: Scope::General,
                value: Some(10),
            },
            ProfileEvent::SetStyle {
                scope: Scope::Project(1),
                value: Some(20),
            },
            ProfileEvent::AddReview {
                scope: Scope::General,
                check: 1,
            },
            ProfileEvent::AddReview {
                scope: Scope::Project(1),
                check: 2,
            },
        ];
        assert_eq!(
            eval_authority(&events, 1, Action::Commit),
            Authority::Granted
        );
        assert_eq!(
            eval_authority(&events, 1, Action::Push),
            Authority::Unspecified
        );
        assert_eq!(
            eval_authority(&events, 2, Action::Commit),
            Authority::Unspecified
        );
        assert_eq!(eval_effective_style(&events, 1), Some(20));
        assert_eq!(eval_effective_style(&events, 2), Some(10));
        assert!(eval_review(&events, 1, 1));
        assert!(eval_review(&events, 1, 2));
        assert!(eval_review(&events, 2, 1));
        assert!(!eval_review(&events, 2, 2));
    }
}
