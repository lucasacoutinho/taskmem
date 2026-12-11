use ephyra::{Gen, any, gens};
use taskmem_scalar::*;

#[ephyra::generator(metrics = u64_metrics)]
fn wide_u64() -> impl Gen<Value = u64> {
    any::<u64>()
}

fn u64_metrics(value: &u64, _: usize) -> Vec<(&'static str, f64)> {
    vec![
        ("zero", f64::from(*value == 0)),
        ("max", f64::from(*value == u64::MAX)),
        (
            "significant bits",
            f64::from(u64::BITS - value.leading_zeros()),
        ),
    ]
}

#[ephyra::generator(metrics = i64_metrics)]
fn wide_i64() -> impl Gen<Value = i64> {
    any::<i64>()
}

fn i64_metrics(value: &i64, _: usize) -> Vec<(&'static str, f64)> {
    vec![
        ("negative", f64::from(*value < 0)),
        ("zero", f64::from(*value == 0)),
        ("max", f64::from(*value == i64::MAX)),
    ]
}

#[ephyra::test(config = crate::coverage_for("taskmem_scalar"))]
fn dyadic_aligned_block_matches_exact_i128_spec(
    #[ephyra(gen = wide_i64())] lo: i64,
    #[ephyra(gen = wide_i64())] hi: i64,
) {
    let actual = dyadic_aligned_block(lo, hi);
    let expected = if lo < 0 || hi <= lo {
        false
    } else {
        let width = i128::from(hi) - i128::from(lo) + 1;
        width >= 2 && (width & (width - 1)) == 0 && (i128::from(lo) % width) == 0
    };
    assert_eq!(actual, expected);

    // Also probe valid power-of-two blocks constructed from `lo`.
    let base = lo.unsigned_abs() & 0xFFFF;
    for shift in 1u32..=12 {
        let w = 1i64 << shift;
        let aligned_lo = (base as i64) & !(w - 1);
        let aligned_hi = aligned_lo + w - 1;
        assert!(dyadic_aligned_block(aligned_lo, aligned_hi));
        let mid = dyadic_midpoint(aligned_lo, aligned_hi);
        assert_eq!(mid, aligned_lo + (w / 2) - 1);
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem_scalar"))]
fn dyadic_midpoint_is_overflow_free(
    #[ephyra(gen = wide_i64())] lo: i64,
    #[ephyra(gen = wide_i64())] hi: i64,
) {
    let mid = dyadic_midpoint(lo, hi);
    if lo < 0 || hi < lo {
        assert_eq!(mid, lo);
    } else {
        let exact = (i128::from(lo) + i128::from(hi)) / 2;
        assert_eq!(i128::from(mid), exact);
        assert!(lo <= mid && mid <= hi);
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem_scalar"))]
fn zoom_span_kind_matches_priority_rules(
    #[ephyra(gen = gens::int(-4i64..=40))] lo: i64,
    #[ephyra(gen = gens::int(-4i64..=40))] hi: i64,
    #[ephyra(gen = gens::int(-1i64..=40))] latest: i64,
) {
    let is_dyadic = dyadic_aligned_block(lo, hi);
    let actual = zoom_span_kind(lo, hi, latest, is_dyadic);
    let expected = if lo < 0 || hi < lo || hi > latest {
        ZOOM_INVALID
    } else if lo == hi {
        ZOOM_LEAF
    } else if is_dyadic {
        ZOOM_DYADIC
    } else if hi - lo < ZOOM_MAX_UNALIGNED_EVENTS as i64 {
        ZOOM_SPAN
    } else {
        ZOOM_SPAN_TOO_WIDE
    };
    assert_eq!(actual, expected);
}

#[ephyra::test(config = crate::coverage_for("taskmem_scalar"))]
fn revision_pin_and_source_limit_match_i128_oracle(
    #[ephyra(gen = wide_i64())] chosen: i64,
    #[ephyra(gen = wide_i64())] latest: i64,
    #[ephyra(gen = wide_i64())] edits: i64,
    invalidated: bool,
) {
    let expected_status = if chosen < -1 {
        REV_INVALID_BELOW_EMPTY
    } else if chosen > latest {
        REV_STALE_FUTURE
    } else if invalidated {
        REV_STALE_EDITED
    } else {
        REV_OK
    };
    assert_eq!(
        revision_pin_status(chosen, latest, invalidated),
        expected_status
    );

    let exact_diff = i128::from(chosen) - i128::from(edits);
    let expected_valid = edits >= 0 && exact_diff >= i128::from(i64::MIN);
    assert_eq!(revision_source_limit_valid(chosen, edits), expected_valid);
}

#[ephyra::test(config = crate::coverage_for("taskmem_scalar"))]
fn read_fact_and_budget_match_contract(
    found: bool,
    #[ephyra(gen = wide_u64())] text_chars: u64,
    #[ephyra(gen = wide_u64())] budget_chars: u64,
    #[ephyra(gen = wide_u64())] max_reads: u64,
) {
    let expected = if !found {
        READ_FACT_ABSENT
    } else if text_chars <= budget_chars {
        READ_FACT_PRESENT
    } else {
        READ_FACT_ABSTAIN
    };
    assert_eq!(read_fact_status(found, text_chars, budget_chars), expected);
    assert_eq!(read_budget_allowed(max_reads), max_reads <= MAX_READS);
}

#[ephyra::test(config = crate::coverage_for("taskmem_scalar"))]
fn arena_scalar_kernels_match_reference(
    #[ephyra(gen = gens::int(0u32..=300))] bits: u32,
    #[ephyra(gen = gens::int(0u64..=40))] payload_len: u64,
    top_byte: u8,
    #[ephyra(gen = wide_u64())] slot_index: u64,
) {
    let bytes = arena_payload_bytes(bits);
    if bits > ARENA_MAX_BITS {
        assert_eq!(bytes, ARENA_INVALID_WIDTH);
        assert!(!arena_payload_shape_valid(bits, payload_len, top_byte));
    } else {
        let expected_len = bits.div_ceil(8);
        assert_eq!(u32::from(bytes), expected_len);
        let rem = bits % 8;
        let expected_shape =
            payload_len == u64::from(expected_len) && (rem == 0 || (top_byte >> rem) == 0);
        assert_eq!(
            arena_payload_shape_valid(bits, payload_len, top_byte),
            expected_shape
        );
    }
    let expected_offset_ok = u128::from(slot_index) * 128 + 127 <= i64::MAX as u128;
    assert_eq!(arena_slot_offset_valid(slot_index), expected_offset_ok);
}

#[ephyra::test(config = crate::coverage_for("taskmem_scalar"))]
fn arena_choose_half_is_monotone_and_fail_closed(
    valid0: bool,
    #[ephyra(gen = wide_u64())] gen0: u64,
    valid1: bool,
    #[ephyra(gen = wide_u64())] gen1: u64,
    equal_slots: bool,
) {
    for (g0, g1) in [(gen0, gen1), (gen0, gen0)] {
        let actual = arena_choose_half(valid0, g0, valid1, g1, equal_slots);
        let expected = match (valid0, valid1) {
            (false, false) => HALF_NONE,
            (true, false) => HALF_ZERO,
            (false, true) => HALF_ONE,
            (true, true) if g1 > g0 => HALF_ONE,
            (true, true) if g0 > g1 => HALF_ZERO,
            (true, true) if equal_slots => HALF_ZERO,
            (true, true) => HALF_CONFLICT,
        };
        assert_eq!(actual, expected);
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem_scalar"))]
fn wake_priority_cap_matches_exact_u128_floor(
    #[ephyra(gen = wide_u64())] budget: u64,
    reserve: bool,
    separator_byte: bool,
) {
    for b in [budget, 0, 499, 500, 8000, u64::MAX] {
        let actual = wake_priority_cap(b, reserve, separator_byte);
        let expected = if !reserve || b < WAKE_PRIORITY_MIN_BUDGET {
            b
        } else {
            let share = ((u128::from(b) * 35) / 100) as u64;
            if separator_byte { share - 1 } else { share }
        };
        assert_eq!(actual, expected);
        assert!(actual <= b);
    }
}

#[ephyra::test(config = crate::coverage_for("taskmem_scalar"))]
fn demand_six_state_and_align64_match_oracles(
    #[ephyra(gen = wide_u64())] obs: u64,
    state: u8,
    symbol: u8,
    #[ephyra(gen = wide_u64())] offset: u64,
) {
    assert_eq!(demand_may_leave_hybrid(obs), obs >= DEMAND_MIN_OBSERVATIONS);

    let table: [[u8; 2]; 6] = [[0, 1], [0, 2], [3, 4], [5, 4], [3, 4], [0, 1]];
    let expected_step = if state < 6 && symbol < 2 {
        table[usize::from(state)][usize::from(symbol)]
    } else {
        SIX_STATE_INVALID
    };
    assert_eq!(six_state_step(state, symbol), expected_step);

    for off in [offset, 0, 1, 63, 64, u64::MAX - 63, u64::MAX - 62, u64::MAX] {
        let valid = align64_valid(off);
        assert_eq!(valid, off <= u64::MAX - 63);
        let rounded = align64_rounded(off);
        if valid {
            assert_eq!(rounded % 64, 0);
            assert!(rounded >= off && rounded - off < 64);
        } else {
            assert_eq!(rounded, 0);
        }
    }
}
