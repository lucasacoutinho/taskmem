#[cfg(verus_keep_ghost)]
use crate::indexed::push_unique;
use crate::indexed::{contains, Interner};
use vstd::prelude::*;

verus! {

/// An indexed keyed-fact claim over a pinned snapshot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IndexedClaim {
    Equals { key: usize, expected_value: usize },
    Exists { key: usize, expected_exists: bool },
}

impl IndexedClaim {
    pub open spec fn key_spec(self) -> usize {
        match self {
            Self::Equals { key, .. } | Self::Exists { key, .. } => key,
        }
    }

    pub fn key(self) -> (k: usize)
        ensures k == self.key_spec()
    {
        match self {
            Self::Equals { key, .. } | Self::Exists { key, .. } => key,
        }
    }

    pub open spec fn holds(self, snapshot: Seq<Option<usize>>) -> bool
        recommends (self.key_spec() as int) < snapshot.len()
    {
        match self {
            Self::Equals { key, expected_value } => snapshot[key as int] == Some(expected_value),
            Self::Exists { key, expected_exists } => (snapshot[key as int] is Some) == expected_exists,
        }
    }

    pub fn eval(self, value: Option<usize>) -> (matched: bool)
        ensures
            match self {
                Self::Equals { expected_value, .. } => matched == (value == Some(expected_value)),
                Self::Exists { expected_exists, .. } => matched == ((value is Some) == expected_exists),
            }
    {
        match self {
            Self::Equals { expected_value, .. } => match value {
                Some(actual) => actual == expected_value,
                None => false,
            },
            Self::Exists { expected_exists, .. } => value.is_some() == expected_exists,
        }
    }
}

/// Partition of distinct requested keys into probed (within budget) and unresolved keys.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IndexedLookupPlan {
    pub probed_keys: Vec<usize>,
    pub unresolved_keys: Vec<usize>,
    pub complete: bool,
}

pub open spec fn disjoint(a: Seq<usize>, b: Seq<usize>) -> bool {
    forall |k: usize| !(#[trigger] a.contains(k) && b.contains(k))
}

/// Deduplicates `keys` in request order and partitions them into at most `budget` probed keys
/// plus the remaining unresolved keys.
pub fn plan_indexed_lookup(keys: &[usize], budget: usize) -> (plan: IndexedLookupPlan)
    ensures
        plan.probed_keys@.no_duplicates(),
        plan.unresolved_keys@.no_duplicates(),
        disjoint(plan.probed_keys@, plan.unresolved_keys@),
        plan.probed_keys@.len() <= budget,
        plan.complete == (plan.unresolved_keys@.len() == 0),
        forall |k: usize| (#[trigger] keys@.contains(k))
            <==> (plan.probed_keys@.contains(k) || plan.unresolved_keys@.contains(k)),
        plan.complete ==> (forall |k: usize| (#[trigger] keys@.contains(k))
            <==> plan.probed_keys@.contains(k)),
{
    let mut probed: Vec<usize> = Vec::new();
    let mut unresolved: Vec<usize> = Vec::new();
    let mut i: usize = 0;

    while i < keys.len()
        invariant
            i <= keys@.len(),
            probed@.no_duplicates(),
            unresolved@.no_duplicates(),
            disjoint(probed@, unresolved@),
            probed@.len() <= budget,
            forall |k: usize| (#[trigger] keys@.take(i as int).contains(k))
                <==> (probed@.contains(k) || unresolved@.contains(k)),
        decreases keys.len() - i,
    {
        let key = keys[i];
        let ghost prefix = keys@.take(i as int);
        let ghost next_prefix = keys@.take(i as int + 1);
        let ghost old_probed = probed@;
        let ghost old_unresolved = unresolved@;
        assert(next_prefix =~= prefix.push(key));

        let in_probed = contains(&probed, key);
        let in_unresolved = contains(&unresolved, key);
        if !in_probed && !in_unresolved {
            if probed.len() < budget {
                proof { push_unique(probed@, key); }
                probed.push(key);
                assert(probed@[probed@.len() - 1] == key);
            } else {
                proof { push_unique(unresolved@, key); }
                unresolved.push(key);
                assert(unresolved@[unresolved@.len() - 1] == key);
            }
        }
        assert(disjoint(probed@, unresolved@)) by {
            assert forall |k: usize| !(#[trigger] probed@.contains(k) && unresolved@.contains(k)) by {
                if probed@.contains(k) && unresolved@.contains(k) {
                    if k == key {
                        if probed@.len() > old_probed.len() {
                            assert(unresolved@ =~= old_unresolved);
                            assert(!old_unresolved.contains(key));
                        } else if unresolved@.len() > old_unresolved.len() {
                            assert(probed@ =~= old_probed);
                            assert(!old_probed.contains(key));
                        } else {
                            assert(probed@ =~= old_probed && unresolved@ =~= old_unresolved);
                        }
                    } else {
                        let p_idx = choose |idx: int| 0 <= idx < probed@.len() && probed@[idx] == k;
                        let u_idx = choose |idx: int| 0 <= idx < unresolved@.len() && unresolved@[idx] == k;
                        assert(old_probed[p_idx] == k);
                        assert(old_unresolved[u_idx] == k);
                        assert(old_probed.contains(k));
                        assert(old_unresolved.contains(k));
                    }
                }
            };
        };
        assert forall |k: usize| (#[trigger] next_prefix.contains(k))
            <==> (probed@.contains(k) || unresolved@.contains(k)) by {
            if next_prefix.contains(k) {
                if k == key {
                    assert(probed@.contains(key) || unresolved@.contains(key));
                } else {
                    let j = choose |j: int| 0 <= j < next_prefix.len() && next_prefix[j] == k;
                    assert(j < i);
                    assert(prefix[j] == k);
                    assert(prefix.contains(k));
                    assert(old_probed.contains(k) || old_unresolved.contains(k));
                    if old_probed.contains(k) {
                        let p_idx = choose |idx: int| 0 <= idx < old_probed.len() && old_probed[idx] == k;
                        assert(probed@[p_idx] == k);
                    } else {
                        let u_idx = choose |idx: int| 0 <= idx < old_unresolved.len() && old_unresolved[idx] == k;
                        assert(unresolved@[u_idx] == k);
                    }
                }
            }
            if probed@.contains(k) || unresolved@.contains(k) {
                if k == key {
                    assert(next_prefix[i as int] == key);
                } else {
                    if probed@.contains(k) {
                        let p_idx = choose |idx: int| 0 <= idx < probed@.len() && probed@[idx] == k;
                        assert(old_probed[p_idx] == k);
                        assert(old_probed.contains(k));
                    } else {
                        let u_idx = choose |idx: int| 0 <= idx < unresolved@.len() && unresolved@[idx] == k;
                        assert(old_unresolved[u_idx] == k);
                        assert(old_unresolved.contains(k));
                    }
                    assert(prefix.contains(k));
                    let j = choose |j: int| 0 <= j < prefix.len() && prefix[j] == k;
                    assert(next_prefix[j] == k);
                }
            }
        };
        i += 1;
    }

    assert(keys@.take(i as int) =~= keys@);
    let complete = unresolved.is_empty();
    IndexedLookupPlan {
        probed_keys: probed,
        unresolved_keys: unresolved,
        complete,
    }
}

/// Verified evaluation outcome of `verify` over a pinned snapshot and read budget.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IndexedVerifyOutcome {
    pub answer: Option<bool>,
    pub probed_keys: Vec<usize>,
    pub checks: Vec<bool>,
    pub unresolved_keys: Vec<usize>,
}

/// Evaluates a sequence of claims against `snapshot` under authoritative probe budget `budget`,
/// reusing cached probes for repeated keys and halting on the first counterexample or budget limit.
pub fn evaluate_indexed_verify(
    claims: &[IndexedClaim],
    snapshot: &[Option<usize>],
    budget: usize,
) -> (out: IndexedVerifyOutcome)
    requires
        forall |i: int| 0 <= i < claims@.len() ==> ((#[trigger] claims@[i]).key_spec() as int) < snapshot@.len(),
    ensures
        out.probed_keys@.no_duplicates(),
        out.probed_keys@.len() <= budget,
        out.unresolved_keys@.no_duplicates(),
        disjoint(out.probed_keys@, out.unresolved_keys@),
        out.checks@.len() <= claims@.len(),
        forall |j: int| 0 <= j < out.checks@.len() ==>
            (#[trigger] out.checks@[j]) == claims@[j].holds(snapshot@),
        match out.answer {
            Some(true) =>
                out.checks@.len() == claims@.len()
                && out.unresolved_keys@.len() == 0
                && (forall |j: int| 0 <= j < claims@.len() ==> (#[trigger] claims@[j]).holds(snapshot@)),
            Some(false) =>
                out.checks@.len() > 0
                && out.unresolved_keys@.len() == 0
                && !claims@[out.checks@.len() - 1].holds(snapshot@)
                && (forall |j: int| 0 <= j < out.checks@.len() - 1 ==> (#[trigger] claims@[j]).holds(snapshot@)),
            None =>
                out.checks@.len() < claims@.len()
                && out.probed_keys@.len() == budget
                && !out.probed_keys@.contains(claims@[out.checks@.len() as int].key_spec())
                && (forall |j: int| 0 <= j < out.checks@.len() ==> (#[trigger] claims@[j]).holds(snapshot@)),
        },
{
    let mut probed: Vec<usize> = Vec::new();
    let mut checks: Vec<bool> = Vec::new();
    let mut answer: Option<bool> = Some(true);
    let mut i: usize = 0;

    while i < claims.len()
        invariant_except_break
            i <= claims@.len(),
            checks@.len() == i,
            answer == Some(true),
            forall |j: int| 0 <= j < i ==> (#[trigger] checks@[j]) == claims@[j].holds(snapshot@),
            forall |j: int| 0 <= j < i ==> (#[trigger] claims@[j]).holds(snapshot@),
        invariant
            probed@.no_duplicates(),
            probed@.len() <= budget,
            checks@.len() <= claims@.len(),
            forall |k: int| 0 <= k < claims@.len() ==> ((#[trigger] claims@[k]).key_spec() as int) < snapshot@.len(),
            forall |j: int| 0 <= j < checks@.len() ==> (#[trigger] checks@[j]) == claims@[j].holds(snapshot@),
        ensures
            match answer {
                Some(true) =>
                    checks@.len() == claims@.len()
                    && (forall |j: int| 0 <= j < claims@.len() ==> (#[trigger] claims@[j]).holds(snapshot@)),
                Some(false) =>
                    checks@.len() > 0
                    && !claims@[checks@.len() - 1].holds(snapshot@)
                    && (forall |j: int| 0 <= j < checks@.len() - 1 ==> (#[trigger] claims@[j]).holds(snapshot@)),
                None =>
                    checks@.len() < claims@.len()
                    && probed@.len() == budget
                    && !probed@.contains(claims@[checks@.len() as int].key_spec())
                    && (forall |j: int| 0 <= j < checks@.len() ==> (#[trigger] claims@[j]).holds(snapshot@)),
            },
        decreases claims.len() - i,
    {
        let claim = claims[i];
        let key = claim.key();
        if !contains(&probed, key) {
            if probed.len() == budget {
                answer = None;
                break;
            }
            proof { push_unique(probed@, key); }
            probed.push(key);
        }
        let matched = claim.eval(snapshot[key]);
        assert(matched == claim.holds(snapshot@));
        checks.push(matched);
        if !matched {
            answer = Some(false);
            break;
        }
        i += 1;
    }

    let mut unresolved: Vec<usize> = Vec::new();
    if answer.is_none() {
        let mut j: usize = checks.len();
        while j < claims.len()
            invariant
                checks@.len() <= j <= claims@.len(),
                probed@.no_duplicates(),
                unresolved@.no_duplicates(),
                disjoint(probed@, unresolved@),
            decreases claims.len() - j,
        {
            let key = claims[j].key();
            if !contains(&probed, key) && !contains(&unresolved, key) {
                proof { push_unique(unresolved@, key); }
                unresolved.push(key);
            }
            j += 1;
        }
    }

    IndexedVerifyOutcome {
        answer,
        probed_keys: probed,
        checks,
        unresolved_keys: unresolved,
    }
}

/// An in-place fact edit entry recorded in `fact_edits(revision, source_seq)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EditEntry {
    pub revision: i64,
    pub source_seq: i64,
}

/// Spec predicate: some edit occurred strictly after `chosen` affecting `source_seq <= limit`.
pub open spec fn pin_invalidated_by_edits(chosen: i64, limit: i64, edits: Seq<EditEntry>) -> bool {
    exists |i: int| 0 <= i < edits.len()
        && (#[trigger] edits[i]).revision > chosen
        && edits[i].source_seq <= limit
}

/// Checks whether a pinned revision `(chosen, source_seq_limit)` is invalidated by `edits`.
pub fn edit_pin_invalidated(chosen: i64, limit: i64, edits: &[EditEntry]) -> (invalidated: bool)
    ensures invalidated == pin_invalidated_by_edits(chosen, limit, edits@)
{
    let mut i: usize = 0;
    while i < edits.len()
        invariant
            i <= edits@.len(),
            forall |j: int| 0 <= j < i ==>
                !((#[trigger] edits@[j]).revision > chosen && edits@[j].source_seq <= limit),
        decreases edits.len() - i,
    {
        if edits[i].revision > chosen && edits[i].source_seq <= limit {
            assert(edits@[i as int].revision > chosen && edits@[i as int].source_seq <= limit);
            return true;
        }
        i += 1;
    }
    false
}

} // verus!

/// String-keyed wrapper around [`plan_indexed_lookup`] used by TaskMem's `ReadView::lookup`.
pub fn plan_lookup_keys(keys: &[String], budget: usize) -> (Vec<String>, Vec<String>, bool) {
    let mut ids = Interner::default();
    let indexed: Vec<usize> = keys.iter().map(|k| ids.id(k.as_str())).collect();
    let plan = plan_indexed_lookup(&indexed, budget);
    let probed = plan
        .probed_keys
        .into_iter()
        .map(|id| ids.names[id].to_owned())
        .collect();
    let unresolved = plan
        .unresolved_keys
        .into_iter()
        .map(|id| ids.names[id].to_owned())
        .collect();
    (probed, unresolved, plan.complete)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lookup_deduplicates_and_enforces_budget() {
        let plan = plan_indexed_lookup(&[2, 0, 2, 1, 0, 3], 2);
        assert_eq!(plan.probed_keys, vec![2, 0]);
        assert_eq!(plan.unresolved_keys, vec![1, 3]);
        assert!(!plan.complete);

        let full = plan_indexed_lookup(&[2, 0, 2, 1, 0, 3], 4);
        assert_eq!(full.probed_keys, vec![2, 0, 1, 3]);
        assert!(full.unresolved_keys.is_empty());
        assert!(full.complete);
    }

    #[test]
    fn verify_reuses_probes_and_stops_on_counterexample_or_budget() {
        let snap = [Some(10), Some(20), None];
        let claims = [
            IndexedClaim::Equals {
                key: 0,
                expected_value: 10,
            },
            IndexedClaim::Exists {
                key: 0,
                expected_exists: true,
            },
            IndexedClaim::Equals {
                key: 1,
                expected_value: 99,
            },
            IndexedClaim::Exists {
                key: 2,
                expected_exists: false,
            },
        ];
        // Repeated key 0 only uses 1 read; key 1 triggers counterexample on 2nd read.
        let out = evaluate_indexed_verify(&claims, &snap, 2);
        assert_eq!(out.answer, Some(false));
        assert_eq!(out.probed_keys, vec![0, 1]);
        assert_eq!(out.checks, vec![true, true, false]);
        assert!(out.unresolved_keys.is_empty());

        // With budget 1, both key 0 claims pass via probe reuse, then key 1 is unresolved.
        let bounded = evaluate_indexed_verify(&claims, &snap, 1);
        assert_eq!(bounded.answer, None);
        assert_eq!(bounded.probed_keys, vec![0]);
        assert_eq!(bounded.checks, vec![true, true]);
        assert_eq!(bounded.unresolved_keys, vec![1, 2]);
    }

    #[test]
    fn edit_invalidation_checks_future_edits_within_prefix() {
        let edits = [
            EditEntry {
                revision: 3,
                source_seq: 1,
            },
            EditEntry {
                revision: 7,
                source_seq: 5,
            },
        ];
        assert!(!edit_pin_invalidated(5, 4, &edits));
        assert!(edit_pin_invalidated(5, 5, &edits));
        assert!(edit_pin_invalidated(2, 1, &edits));
    }
}
