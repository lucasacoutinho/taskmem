use core::ops::ControlFlow;
use ephyra::{Gen, GenExt, Source, gens};
use std::collections::HashSet;
use taskmem_core::{
    arena::{HalfSelection, decode_slot_body, encode_slot_body, select_record_half},
    coordination::{
        AcquireDecision, FactPrecondition, FactVersion, FenceDecision, LeaseSlot, deadline,
        decide_acquire, decide_release, decide_renew,
    },
    demand::{MIN_SELECTION_OBSERVATIONS, ProbeSpec, order_probes, select_retrieval_mode},
    dyadic::{DyadicBlock, dyadic_children, plan_nap_tasks, strict_ancestor_indices},
    evidence::{
        EditEntry, IndexedClaim, edit_pin_invalidated, evaluate_indexed_verify, plan_indexed_lookup,
    },
    profile::{
        Action, Authority, ProfileEffect, ProfileEvent, Scope, eval_authority,
        eval_effective_style, eval_review, filter_durable_events,
    },
    shift::BitShiftRegister,
};

fn draw_probe_specs(source: &mut Source) -> Vec<ProbeSpec> {
    let n = source.int(0usize..=10);
    (0..n)
        .map(|_| {
            let cost = source.int(1u64..=1000);
            let den = source.int(2u64..=100);
            let pass_num = source.int(0u64..den);
            ProbeSpec {
                cost,
                pass_num,
                den,
            }
        })
        .collect()
}

#[ephyra::generator(metrics = probe_spec_metrics)]
fn probe_specs() -> impl Gen<Value = Vec<ProbeSpec>> {
    draw_probe_specs
        .with_shrink(|specs, visit| {
            if !specs.is_empty() {
                visit(specs[..specs.len() - 1].to_vec())?;
            }
            for i in 0..specs.len() {
                if specs[i].cost > 1 {
                    let mut next = specs.clone();
                    next[i].cost /= 2;
                    if next[i].cost == 0 {
                        next[i].cost = 1;
                    }
                    visit(next)?;
                }
            }
            ControlFlow::Continue(())
        })
        .with_mutate(|specs, source| {
            let mut next = specs.clone();
            if next.is_empty() || source.bool() {
                let den = source.int(2u64..=100);
                next.push(ProbeSpec {
                    cost: source.int(1u64..=1000),
                    pass_num: source.int(0u64..den),
                    den,
                });
            } else {
                let idx = source.int(0..next.len());
                next[idx].cost = source.int(1u64..=1000);
            }
            next
        })
}

#[expect(
    clippy::ptr_arg,
    reason = "ephyra::__check_generator requires Fn(&G::Value, usize)"
)]
fn probe_spec_metrics(specs: &Vec<ProbeSpec>, _: usize) -> Vec<(&'static str, f64)> {
    vec![
        ("count", specs.len() as f64),
        (
            "max_cost",
            specs.iter().map(|p| p.cost).max().unwrap_or(0) as f64,
        ),
    ]
}

fn expected_conjunction_work(probes: &[ProbeSpec], order: &[usize]) -> f64 {
    let mut work = 0.0;
    let mut reach = 1.0;
    for &i in order {
        work += reach * (probes[i].cost as f64);
        reach *= (probes[i].pass_num as f64) / (probes[i].den as f64);
    }
    work
}

#[ephyra::test(config = crate::coverage_for("taskmem_core"))]
fn indexed_lookup_and_verify_respect_budget_and_semantics(
    #[ephyra(gen = gens::vec(gens::int(0usize..=7)).len(0..=16))] keys: Vec<usize>,
    #[ephyra(gen = gens::int(0usize..=10))] budget: usize,
    #[ephyra(gen = gens::vec(gens::option(gens::int(0usize..=3))).len(8..=8))] snapshot: Vec<
        Option<usize>,
    >,
) {
    let plan = plan_indexed_lookup(&keys, budget);
    assert!(plan.probed_keys.len() <= budget);
    assert_eq!(plan.complete, plan.unresolved_keys.is_empty());
    let probed_set: HashSet<usize> = plan.probed_keys.iter().copied().collect();
    let unres_set: HashSet<usize> = plan.unresolved_keys.iter().copied().collect();
    assert_eq!(probed_set.len(), plan.probed_keys.len());
    assert_eq!(unres_set.len(), plan.unresolved_keys.len());
    assert!(probed_set.is_disjoint(&unres_set));
    let all_set: HashSet<usize> = keys.iter().copied().collect();
    let union: HashSet<usize> = probed_set.union(&unres_set).copied().collect();
    assert_eq!(all_set, union);

    let claims: Vec<IndexedClaim> = keys
        .iter()
        .enumerate()
        .map(|(i, &k)| {
            if i % 2 == 0 {
                IndexedClaim::Exists {
                    key: k,
                    expected_exists: snapshot[k].is_some(),
                }
            } else {
                IndexedClaim::Equals {
                    key: k,
                    expected_value: i % 4,
                }
            }
        })
        .collect();
    let out = evaluate_indexed_verify(&claims, &snapshot, budget);
    assert!(out.probed_keys.len() <= budget);
    let unique_probed: HashSet<usize> = out.probed_keys.iter().copied().collect();
    assert_eq!(unique_probed.len(), out.probed_keys.len());
    match out.answer {
        Some(true) => {
            assert_eq!(out.checks.len(), claims.len());
            assert!(out.checks.iter().all(|&b| b));
            assert!(out.unresolved_keys.is_empty());
        }
        Some(false) => {
            assert!(!out.checks.is_empty());
            assert!(!out.checks[out.checks.len() - 1]);
            assert!(out.checks[..out.checks.len() - 1].iter().all(|&b| b));
            assert!(out.unresolved_keys.is_empty());
        }
        None => {
            assert_eq!(out.probed_keys.len(), budget);
            assert!(out.checks.iter().all(|&b| b));
            assert!(out.checks.len() < claims.len());
            assert!(!unique_probed.contains(&claims[out.checks.len()].key()));
        }
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem_core"))]
fn edit_pin_invalidation_matches_reference(
    #[ephyra(gen = gens::int(-1i64..=30))] chosen: i64,
    #[ephyra(gen = gens::int(-1i64..=30))] limit: i64,
    #[ephyra(gen = gens::vec((gens::int(0i64..=35), gens::int(0i64..=35))).len(0..=12))] raw_edits: Vec<
        (i64, i64),
    >,
) {
    let edits: Vec<EditEntry> = raw_edits
        .into_iter()
        .map(|(revision, source_seq)| EditEntry {
            revision,
            source_seq,
        })
        .collect();
    let expected = edits
        .iter()
        .any(|e| e.revision > chosen && e.source_seq <= limit);
    assert_eq!(edit_pin_invalidated(chosen, limit, &edits), expected);
}

#[ephyra::test(config = crate::coverage_for("taskmem_core"))]
fn dyadic_nap_converges_to_complete_tree(
    #[ephyra(gen = gens::int(0u64..=24))] event_count: u64,
    #[ephyra(gen = gens::int(1usize..=8))] batch_limit: usize,
) {
    let mut existing: Vec<DyadicBlock> = Vec::new();
    for _ in 0..32 {
        let tasks = plan_nap_tasks(event_count, &existing, batch_limit);
        assert!(tasks.len() <= batch_limit);
        if tasks.is_empty() {
            break;
        }
        for pair in tasks.windows(2) {
            assert!(pair[0].hi - pair[0].lo <= pair[1].hi - pair[1].lo);
        }
        for b in &tasks {
            assert!(b.lo < b.hi && b.hi < event_count);
            assert!(!existing.contains(b));
            let (left, right) = dyadic_children(*b);
            assert_eq!(left.lo, b.lo);
            assert_eq!(right.hi, b.hi);
            assert_eq!(left.hi + 1, right.lo);
            if b.hi - b.lo + 1 >= 4 {
                assert!(existing.contains(&left) && existing.contains(&right));
            }
            existing.push(*b);
        }
    }
    assert!(plan_nap_tasks(event_count, &existing, batch_limit).is_empty());

    // Any leaf edit invalidates strictly containing summaries only.
    if event_count > 0 {
        let target = DyadicBlock {
            lo: event_count / 2,
            hi: event_count / 2,
        };
        let anc = strict_ancestor_indices(&existing, target);
        for (i, b) in existing.iter().enumerate() {
            let expected = b.lo <= target.lo && b.hi >= target.hi && *b != target;
            assert_eq!(anc.contains(&i), expected);
        }
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem_core"))]
fn arena_core_codec_and_half_selection_roundtrip(
    #[ephyra(gen = gens::int(0u32..=256))] bits: u32,
    gen0: u64,
    gen1: u64,
    #[ephyra(gen = gens::vec(gens::int(0u8..=255)).len(0..=32))] raw_payload: Vec<u8>,
    receipt: [u8; 12],
) {
    let byte_len = bits.div_ceil(8) as usize;
    let mut payload = raw_payload;
    payload.resize(byte_len, 0);
    if !bits.is_multiple_of(8) && !payload.is_empty() {
        payload[0] &= (1u8 << (bits % 8)) - 1;
    }
    let body = encode_slot_body(bits, gen0, &payload, &receipt).unwrap();
    let decoded = decode_slot_body(bits, &body).unwrap();
    assert_eq!(decoded.generation, gen0);
    assert_eq!(decoded.bits, bits);
    assert_eq!(decoded.payload, payload);
    assert_eq!(decoded.receipt, receipt);

    let mut other = decoded.clone();
    other.generation = gen1;
    let expected = if gen1 > gen0 {
        HalfSelection::Half1
    } else {
        HalfSelection::Half0
    };
    assert_eq!(select_record_half(Some(&decoded), Some(&other)), expected);
    assert_eq!(
        select_record_half(Some(&decoded), None),
        HalfSelection::Half0
    );
    assert_eq!(
        select_record_half(None, Some(&decoded)),
        HalfSelection::Half1
    );
}

#[ephyra::test(config = crate::coverage_for("taskmem_core"))]
fn profile_isolation_precedence_and_durability(
    #[ephyra(gen = gens::vec((gens::int(0u8..=5), gens::int(0usize..=3), gens::int(0u8..=2))).len(0..=20))]
    ops: Vec<(u8, usize, u8)>,
) {
    let mut effects: Vec<ProfileEffect> = Vec::new();
    for (kind, repo, arg) in ops {
        let action = if arg % 2 == 0 {
            Action::Commit
        } else {
            Action::Push
        };
        let auth = match arg {
            0 => Authority::Unspecified,
            1 => Authority::Granted,
            _ => Authority::Denied,
        };
        let scope = if kind % 2 == 0 {
            Scope::General
        } else {
            Scope::Project(repo)
        };
        match kind {
            0 | 1 => effects.push(ProfileEffect::Remember(ProfileEvent::Permission {
                repo,
                action,
                status: auth,
            })),
            2 | 3 => effects.push(ProfileEffect::Remember(ProfileEvent::SetStyle {
                scope,
                value: (arg > 0).then_some(usize::from(arg)),
            })),
            4 => effects.push(ProfileEffect::Remember(ProfileEvent::AddReview {
                scope,
                check: usize::from(arg),
            })),
            _ => effects.push(ProfileEffect::Current { repo, action }),
        }
    }
    let durable = filter_durable_events(&effects);
    assert_eq!(
        durable.len(),
        effects
            .iter()
            .filter(|e| matches!(e, ProfileEffect::Remember(_)))
            .count()
    );

    // Repository isolation check: appending permission for repo 0 must not alter repo 1.
    let before_r1_commit = eval_authority(&durable, 1, Action::Commit);
    let before_r0_push = eval_authority(&durable, 0, Action::Push);
    let mut extended = durable.clone();
    extended.push(ProfileEvent::Permission {
        repo: 0,
        action: Action::Commit,
        status: Authority::Granted,
    });
    assert_eq!(
        eval_authority(&extended, 0, Action::Commit),
        Authority::Granted
    );
    assert_eq!(eval_authority(&extended, 0, Action::Push), before_r0_push);
    assert_eq!(
        eval_authority(&extended, 1, Action::Commit),
        before_r1_commit
    );

    // General review check enables across every repo.
    let mut with_gen_review = durable.clone();
    with_gen_review.push(ProfileEvent::AddReview {
        scope: Scope::General,
        check: 7,
    });
    assert!(eval_review(&with_gen_review, 0, 7));
    assert!(eval_review(&with_gen_review, 3, 7));

    // Project style overrides general style.
    let mut with_style = durable;
    with_style.push(ProfileEvent::SetStyle {
        scope: Scope::General,
        value: Some(11),
    });
    with_style.push(ProfileEvent::SetStyle {
        scope: Scope::Project(2),
        value: Some(22),
    });
    assert_eq!(eval_effective_style(&with_style, 2), Some(22));
}

#[ephyra::test(config = crate::coverage_for("taskmem_core"))]
fn demand_selector_and_probe_ordering_are_optimal(
    raw_misses: [u64; 3],
    #[ephyra(gen = gens::int(0usize..=12))] obs: usize,
    #[ephyra(gen = probe_specs())] probes: Vec<ProbeSpec>,
) {
    let misses = [
        u128::from(raw_misses[0]),
        u128::from(raw_misses[1]),
        u128::from(raw_misses[2]),
    ];
    let selected = select_retrieval_mode(&misses, obs);
    assert!(selected < 3);
    if obs < MIN_SELECTION_OBSERVATIONS {
        assert_eq!(selected, 0);
    } else {
        for (i, &m) in misses.iter().enumerate() {
            assert!(misses[selected] <= m);
            if i < selected {
                assert!(m > misses[selected]);
            }
        }
    }

    let order = order_probes(&probes);
    assert_eq!(order.len(), probes.len());
    let opt_work = expected_conjunction_work(&probes, &order);
    // Every adjacent swap has expected work >= opt_work (within floating rounding).
    for i in 0..order.len().saturating_sub(1) {
        let mut swapped = order.clone();
        swapped.swap(i, i + 1);
        let alt_work = expected_conjunction_work(&probes, &swapped);
        assert!(opt_work <= alt_work + 1e-9);
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem_core"))]
fn bit_shift_register_matches_bool_vec_oracle(
    #[ephyra(gen = gens::int(0u32..=260))] width: u32,
    #[ephyra(gen = gens::vec(gens::bool()).len(0..=80))] stream: Vec<bool>,
) {
    let mut reg = BitShiftRegister::new(&[], width);
    let mut oracle = vec![false; width as usize];
    for bit in stream {
        let expected_top = oracle.last().copied().unwrap_or(false);
        assert_eq!(reg.top(), expected_top);
        reg.push(bit);
        if !oracle.is_empty() {
            oracle.rotate_right(1);
            oracle[0] = bit;
        }
        for (idx, &expected) in oracle.iter().enumerate() {
            assert_eq!(reg.bit_at(idx as u32), expected);
        }
        // High unused bits in the last limb must remain zero.
        let rem = width % 64;
        if rem != 0 {
            let last = *reg.limbs().last().unwrap();
            assert_eq!(last >> rem, 0);
        }
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem_core"))]
fn coordination_fact_preconditions_match_version_semantics(
    #[ephyra(gen = gens::option((gens::int(0u64..=8), gens::int(0u64..=12))))] current: Option<(
        u64,
        u64,
    )>,
    #[ephyra(gen = gens::int(0u64..=8))] expected_seq: u64,
    #[ephyra(gen = gens::option(gens::int(0u64..=12)))] expected_rev: Option<u64>,
) {
    let version = current.map(|(seq, revision)| FactVersion { seq, revision });
    assert_eq!(FactPrecondition::Absent.holds(version), version.is_none());
    let cond = FactPrecondition::Current {
        seq: expected_seq,
        revision: expected_rev,
    };
    let expected = match version {
        Some(v) => v.seq == expected_seq && expected_rev.is_none_or(|r| v.revision == r),
        None => false,
    };
    assert_eq!(cond.holds(version), expected);
}

#[ephyra::test(config = crate::coverage_for("taskmem_core"))]
fn coordination_lease_transitions_preserve_mutual_exclusion_and_monotonic_epochs(
    #[ephyra(gen = gens::vec((
        gens::int(0u8..=3),
        gens::int(0u8..=2),
        gens::int(0u64..=20),
        gens::int(1u64..=15),
        gens::int(0u64..=12),
    )).len(1..=40))]
    ops: Vec<(u8, u8, u64, u64, u64)>,
) {
    let mut now_ms: u64 = 100;
    let mut slot_holder: Option<u8> = None;
    let mut slot_epoch: u64 = 0;
    let mut slot_expires: u64 = 0;
    let mut granted_epochs: Vec<(u64, u8)> = Vec::new();

    for (op, caller, dt, ttl, presented_epoch) in ops {
        now_ms = now_ms.saturating_add(dt);
        let slot = match slot_holder {
            None if slot_epoch == 0 => LeaseSlot::Vacant,
            None => LeaseSlot::Released { epoch: slot_epoch },
            Some(h) => LeaseSlot::Held {
                epoch: slot_epoch,
                by_caller: h == caller,
                expires_at_ms: slot_expires,
            },
        };
        let active_before = slot.active(now_ms);
        assert_eq!(slot.epoch(), slot_epoch);
        match op {
            0 => {
                // Acquire
                match decide_acquire(slot, now_ms) {
                    AcquireDecision::Granted { epoch } => {
                        assert!(!active_before);
                        assert_eq!(epoch, slot_epoch + 1);
                        assert!(granted_epochs.last().is_none_or(|&(prev, _)| epoch > prev));
                        let exp = deadline(now_ms, ttl).unwrap();
                        slot_holder = Some(caller);
                        slot_epoch = epoch;
                        slot_expires = exp;
                        granted_epochs.push((epoch, caller));
                    }
                    AcquireDecision::Extended { epoch } => {
                        assert!(active_before);
                        assert_eq!(slot_holder, Some(caller));
                        assert_eq!(epoch, slot_epoch);
                        slot_expires = deadline(now_ms, ttl).unwrap();
                    }
                    AcquireDecision::Busy { epoch } => {
                        assert!(active_before);
                        assert_ne!(slot_holder, Some(caller));
                        assert_eq!(epoch, slot_epoch);
                    }
                    AcquireDecision::Exhausted => {
                        assert!(!active_before);
                        assert_eq!(slot_epoch, u64::MAX);
                    }
                }
            }
            1 => {
                // Renew
                match decide_renew(slot, presented_epoch, now_ms) {
                    FenceDecision::Accepted => {
                        assert!(active_before);
                        assert_eq!(slot_holder, Some(caller));
                        assert_eq!(slot_epoch, presented_epoch);
                        slot_expires = deadline(now_ms, ttl).unwrap();
                    }
                    FenceDecision::Expired { epoch } => {
                        assert!(!active_before);
                        assert_eq!(slot_holder, Some(caller));
                        assert_eq!(slot_epoch, presented_epoch);
                        assert_eq!(epoch, presented_epoch);
                    }
                    FenceDecision::Fenced { epoch } => {
                        assert!(slot_holder != Some(caller) || slot_epoch != presented_epoch);
                        assert_eq!(epoch, slot_epoch);
                    }
                }
            }
            2 => {
                // Release
                match decide_release(slot, presented_epoch) {
                    FenceDecision::Accepted => {
                        assert_eq!(slot_holder, Some(caller));
                        assert_eq!(slot_epoch, presented_epoch);
                        slot_holder = None;
                        slot_expires = 0;
                    }
                    FenceDecision::Fenced { epoch } => {
                        assert!(slot_holder != Some(caller) || slot_epoch != presented_epoch);
                        assert_eq!(epoch, slot_epoch);
                    }
                    FenceDecision::Expired { .. } => unreachable!("release never reports expired"),
                }
            }
            _ => {
                // Boundary check for deadline overflow
                assert_eq!(deadline(u64::MAX - 5, 6), None);
                assert_eq!(deadline(u64::MAX - 5, 5), Some(u64::MAX));
            }
        }
        // Invariant: epoch never decreases across any transition.
        assert!(granted_epochs.last().is_none_or(|&(e, _)| slot_epoch >= e));
    }
}
