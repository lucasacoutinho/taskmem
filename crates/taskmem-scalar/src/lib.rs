#![no_std]
#![forbid(unsafe_code)]
// Guarded subtractions and explicit priority branches stay call-free in MIR for Anneal Profile v1.
#![allow(clippy::implicit_saturating_sub, clippy::if_same_then_else)]

//! Zero-dependency scalar decision kernels for TaskMem.
//!
//! Every public function stays inside Anneal's scalar MIR profile
//! (pointer-free, panic-free, overflow-free, no heap allocation, no returning
//! function calls) with compact acyclic MIR so `cargo anneal verify` proves
//! whole-crate UB-freedom, termination, and functional contracts in Lean 4.

// Zoom interval classification codes (`src/service/summary.rs`).
pub const ZOOM_INVALID: u8 = 0;
pub const ZOOM_LEAF: u8 = 1;
pub const ZOOM_DYADIC: u8 = 2;
pub const ZOOM_SPAN: u8 = 3;
pub const ZOOM_SPAN_TOO_WIDE: u8 = 4;

// Unaligned contiguous zoom limit (`src/service/summary.rs`).
pub const ZOOM_MAX_UNALIGNED_EVENTS: u64 = 16;

// Revision pin admission codes (`src/storage/evidence.rs`).
pub const REV_OK: u8 = 0;
pub const REV_INVALID_BELOW_EMPTY: u8 = 1;
pub const REV_STALE_FUTURE: u8 = 2;
pub const REV_STALE_EDITED: u8 = 3;

// Keyed read_fact verdict codes (`src/service/evidence.rs`).
pub const READ_FACT_ABSENT: u8 = 0;
pub const READ_FACT_PRESENT: u8 = 1;
pub const READ_FACT_ABSTAIN: u8 = 2;

// Maximum authoritative key reads per lookup/verify (`src/domain/evidence.rs`).
pub const MAX_READS: u64 = 128;

// Register arena `.tmreg` constants (`src/storage/arena.rs`).
pub const ARENA_MAX_BITS: u32 = 256;
pub const ARENA_INVALID_WIDTH: u8 = 0xFF;
pub const ARENA_MAX_SLOT_INDEX: u64 = (i64::MAX as u64 - 127) / 128;

// Two-half `.tmreg` slot selection codes (`src/storage/arena.rs`).
pub const HALF_NONE: u8 = 0;
pub const HALF_ZERO: u8 = 1;
pub const HALF_ONE: u8 = 2;
pub const HALF_CONFLICT: u8 = 3;

// Wake priority cap constants (`src/service/recall.rs`).
pub const WAKE_PRIORITY_MIN_BUDGET: u64 = 500;
pub const WAKE_PRIORITY_NUMERATOR: u64 = 35;
pub const WAKE_PRIORITY_DENOMINATOR: u64 = 100;

// Demand mode-selection observation floor (`src/service/recall.rs`).
pub const DEMAND_MIN_OBSERVATIONS: u64 = 5;

// Six-state clockless binary memory sentinel (`src/math/theory/six_state.rs`).
pub const SIX_STATE_INVALID: u8 = 0xFF;

/// Whether `[lo, hi]` is a complete aligned dyadic summary block
/// (`lo >= 0`, `hi > lo`, `width = hi - lo + 1` is a power of two >= 2, and `lo % width == 0`).
pub fn dyadic_aligned_block(lo: i64, hi: i64) -> bool {
    let lo_nonneg = (lo >= 0) as u8;
    let hi_gt_lo = (hi > lo) as u8;
    let lo_u = if lo >= 0 { lo as u64 } else { 0 };
    let hi_u = if hi >= 0 { hi as u64 } else { 0 };
    let diff = if hi_u > lo_u { hi_u - lo_u } else { 0 };
    let width = if diff < u64::MAX { diff + 1 } else { 0 };
    let mask = if width >= 1 { width - 1 } else { 0 };
    let pow2 = ((width >= 2) as u8) & (((width & mask) == 0) as u8);
    let aligned = ((lo_u & mask) == 0) as u8;
    (lo_nonneg & hi_gt_lo & pow2 & aligned) != 0
}

/// Overflow-free midpoint `lo + (hi - lo) / 2` for a valid non-negative interval `0 <= lo <= hi`.
/// Returns `lo` unchanged if `lo < 0 || hi < lo`.
pub fn dyadic_midpoint(lo: i64, hi: i64) -> i64 {
    let valid = ((lo >= 0) as u8) & ((hi >= lo) as u8);
    let lo_u = if lo >= 0 { lo as u64 } else { 0 };
    let hi_u = if hi >= 0 { hi as u64 } else { 0 };
    let delta = if hi_u >= lo_u { hi_u - lo_u } else { 0 };
    let half = delta >> 1;
    let mid_u = if lo_u <= u64::MAX - half {
        lo_u + half
    } else {
        0
    };
    if valid != 0 { mid_u as i64 } else { lo }
}

/// Classifies a `zoom(lo, hi)` request against `latest_revision` and whether `[lo, hi]`
/// is an aligned dyadic block (from `dyadic_aligned_block`) (`src/service/summary.rs`).
pub fn zoom_span_kind(lo: i64, hi: i64, latest_revision: i64, is_dyadic: bool) -> u8 {
    let valid = ((lo >= 0) as u8) & ((hi >= lo) as u8) & ((hi <= latest_revision) as u8);
    let is_leaf = (lo == hi) as u8;
    let lo_u = if lo >= 0 { lo as u64 } else { 0 };
    let hi_u = if hi >= 0 { hi as u64 } else { 0 };
    let diff = if hi_u >= lo_u { hi_u - lo_u } else { 0 };
    let is_short = (diff < ZOOM_MAX_UNALIGNED_EVENTS) as u8;
    let d = is_dyadic as u8;
    let mut code = ZOOM_SPAN_TOO_WIDE;
    code = is_short * ZOOM_SPAN + (1 - is_short) * code;
    code = d * ZOOM_DYADIC + (1 - d) * code;
    code = is_leaf * ZOOM_LEAF + (1 - is_leaf) * code;
    valid * code
}

/// Evaluates revision-pin admission in exact priority order (`src/storage/evidence.rs`):
/// `REV_INVALID_BELOW_EMPTY` (1), `REV_STALE_FUTURE` (2), `REV_STALE_EDITED` (3), or `REV_OK` (0).
pub fn revision_pin_status(chosen: i64, latest: i64, invalidated_by_edit: bool) -> u8 {
    let b3 = invalidated_by_edit as u8;
    let b2 = (chosen > latest) as u8;
    let b1 = (chosen < -1) as u8;
    let mut code = REV_OK;
    code = b3 * REV_STALE_EDITED + (1 - b3) * code;
    code = b2 * REV_STALE_FUTURE + (1 - b2) * code;
    b1 * REV_INVALID_BELOW_EMPTY + (1 - b1) * code
}

/// Whether `chosen - edit_count` is well-defined without signed underflow for `edit_count >= 0`.
pub fn revision_source_limit_valid(chosen: i64, edit_count: i64) -> bool {
    let nonneg = (edit_count >= 0) as u8;
    let chosen_nonneg = (chosen >= 0) as u8;
    let dist_from_min = (chosen as u64) ^ 0x8000_0000_0000_0000u64;
    let edit_u = if edit_count >= 0 {
        edit_count as u64
    } else {
        0
    };
    let neg_ok = (dist_from_min >= edit_u) as u8;
    (nonneg & (chosen_nonneg | neg_ok)) != 0
}

/// Classifies a single-key `read_fact` outcome under a character budget (`src/service/evidence.rs`).
pub fn read_fact_status(found: bool, text_chars: u64, budget_chars: u64) -> u8 {
    let over = (text_chars > budget_chars) as u8;
    let present_or_abstain = over * READ_FACT_ABSTAIN + (1 - over) * READ_FACT_PRESENT;
    (found as u8) * present_or_abstain
}

/// Whether `max_reads` is inside TaskMem's authoritative probe budget (`0..=128`).
pub fn read_budget_allowed(max_reads: u64) -> bool {
    max_reads <= MAX_READS
}

/// Packed byte width `ceil(bits / 8)` for a `.tmreg` register slot (`bits <= 256`),
/// or `ARENA_INVALID_WIDTH` (`0xFF`) if `bits > 256`.
pub fn arena_payload_bytes(bits: u32) -> u8 {
    if bits <= ARENA_MAX_BITS {
        ((bits + 7) >> 3) as u8
    } else {
        ARENA_INVALID_WIDTH
    }
}

/// Validates `.tmreg` payload bit width, byte length, and zero-masked unused high bits.
/// For `bits == 0`, `payload_len` must be `0` and `top_byte` is ignored.
pub fn arena_payload_shape_valid(bits: u32, payload_len: u64, top_byte: u8) -> bool {
    let in_range = bits <= ARENA_MAX_BITS;
    let expected_len = if in_range {
        ((bits + 7) >> 3) as u64
    } else {
        0
    };
    let rem = bits & 7;
    let masked_ok = if rem == 0 {
        true
    } else {
        (top_byte >> (rem as u8)) == 0
    };
    ((in_range as u8) & ((payload_len == expected_len) as u8) & (masked_ok as u8)) != 0
}

/// Whether `index * 128` fits in signed 64-bit positional file I/O (`pread`/`pwrite`).
pub fn arena_slot_offset_valid(index: u64) -> bool {
    index <= ARENA_MAX_SLOT_INDEX
}

/// Selects the winning half of a two-half `.tmreg` record (`src/storage/arena.rs::select`).
///
/// Returns `HALF_NONE` (0) if neither half is valid, `HALF_ZERO` (1) or `HALF_ONE` (2) for the
/// strictly higher valid generation (or `HALF_ZERO` when both halves carry equal identical slots),
/// and `HALF_CONFLICT` (3) when both halves are valid with equal generation and differing contents.
pub fn arena_choose_half(
    valid0: bool,
    gen0: u64,
    valid1: bool,
    gen1: u64,
    equal_slots: bool,
) -> u8 {
    if !valid0 {
        if valid1 { HALF_ONE } else { HALF_NONE }
    } else if !valid1 {
        HALF_ZERO
    } else if gen1 > gen0 {
        HALF_ONE
    } else if gen0 > gen1 {
        HALF_ZERO
    } else if equal_slots {
        HALF_ZERO
    } else {
        HALF_CONFLICT
    }
}

/// Computes the priority-section character cap for `wake` (`src/service/recall.rs`).
///
/// When `reserve` holds and `budget_chars >= 500`, caps priority items at
/// `floor(budget_chars * 35 / 100)` (minus 1 when `separator_byte` reserves a newline),
/// leaving at least 65% of the budget for query matches and history.
/// Exact and overflow-free for all `u64` without division instructions (`35/100 == 7/20`).
pub fn wake_priority_cap(budget_chars: u64, reserve: bool, separator_byte: bool) -> u64 {
    let apply = ((reserve as u8) & ((budget_chars >= WAKE_PRIORITY_MIN_BUDGET) as u8)) != 0;
    // Exact floor(budget_chars / 20) via reciprocal ceil(2^66 / 5) = 0xCCCC_CCCC_CCCC_CCCD.
    let q20_raw = (((budget_chars as u128) * 0xCCCC_CCCC_CCCC_CCCDu128) >> 68) as u64;
    let q20 = if q20_raw <= 922_337_203_685_477_580u64 {
        q20_raw
    } else {
        0
    };
    let prod20 = q20 * 20;
    let rem = if budget_chars >= prod20 {
        budget_chars - prod20
    } else {
        0
    };
    let rem_clamped = if rem < 20 { rem } else { 0 };
    // Exact floor((rem_clamped * 7) / 20) for 0 <= rem_clamped <= 19.
    let rem_share = ((rem_clamped * 7) * 52_429u64) >> 20;
    let share = q20 * 7 + rem_share;
    let adjusted = if separator_byte {
        if share >= 1 { share - 1 } else { 0 }
    } else {
        share
    };
    if apply { adjusted } else { budget_chars }
}

/// Whether empirical demand feedback has enough weighted observations (`>= 5`) to leave `hybrid`.
pub fn demand_may_leave_hybrid(weighted_observations: u64) -> bool {
    weighted_observations >= DEMAND_MIN_OBSERVATIONS
}

/// Exact transition function of the D=2 clockless six-state binary memory
/// (`manuscript/TaskMemManuscript/SixState.lean`, `src/math/theory/six_state.rs`).
///
/// Returns `SIX_STATE_INVALID` (`0xFF`) if `state >= 6` or `symbol >= 2`.
pub fn six_state_step(state: u8, symbol: u8) -> u8 {
    let s0 = (state == 0) as u8;
    let s1 = (state == 1) as u8;
    let s2 = (state == 2) as u8;
    let s3 = (state == 3) as u8;
    let s4 = (state == 4) as u8;
    let s5 = (state == 5) as u8;
    let valid = ((state < 6) as u8) & ((symbol < 2) as u8);
    let b = (symbol == 1) as u8;
    let out = s0 * b + s1 * (2 * b) + s2 * (3 + b) + s3 * (5 - b) + s4 * (3 + b) + s5 * b;
    valid * out + (1 - valid) * SIX_STATE_INVALID
}

/// Whether `offset` can be rounded up to a 64-byte `.tmidx` boundary without `u64` overflow.
pub fn align64_valid(offset: u64) -> bool {
    offset <= u64::MAX - 63
}

/// Rounds `offset` up to a 64-byte `.tmidx` boundary when `offset <= u64::MAX - 63`;
/// returns `0` on overflow.
pub fn align64_rounded(offset: u64) -> u64 {
    if offset <= u64::MAX - 63 {
        (offset + 63) & !63u64
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dyadic_and_zoom_classification() {
        assert!(!dyadic_aligned_block(0, 0));
        assert!(dyadic_aligned_block(0, 1));
        assert!(!dyadic_aligned_block(1, 2));
        assert!(dyadic_aligned_block(4, 7));
        assert!(!dyadic_aligned_block(-2, -1));
        assert!(dyadic_aligned_block(0, i64::MAX));
        assert_eq!(dyadic_midpoint(0, 7), 3);
        assert_eq!(dyadic_midpoint(i64::MAX - 2, i64::MAX), i64::MAX - 1);

        assert_eq!(zoom_span_kind(-1, 0, 10, false), ZOOM_INVALID);
        assert_eq!(zoom_span_kind(5, 4, 10, false), ZOOM_INVALID);
        assert_eq!(zoom_span_kind(0, 11, 10, false), ZOOM_INVALID);
        assert_eq!(zoom_span_kind(3, 3, 10, false), ZOOM_LEAF);
        assert_eq!(
            zoom_span_kind(4, 7, 10, dyadic_aligned_block(4, 7)),
            ZOOM_DYADIC
        );
        assert_eq!(
            zoom_span_kind(1, 3, 10, dyadic_aligned_block(1, 3)),
            ZOOM_SPAN
        );
        assert_eq!(
            zoom_span_kind(1, 16, 20, dyadic_aligned_block(1, 16)),
            ZOOM_SPAN
        );
        assert_eq!(
            zoom_span_kind(1, 17, 20, dyadic_aligned_block(1, 17)),
            ZOOM_SPAN_TOO_WIDE
        );
    }

    #[test]
    fn revision_and_read_fact_priority() {
        assert_eq!(revision_pin_status(-2, 10, true), REV_INVALID_BELOW_EMPTY);
        assert_eq!(revision_pin_status(11, 10, true), REV_STALE_FUTURE);
        assert_eq!(revision_pin_status(5, 10, true), REV_STALE_EDITED);
        assert_eq!(revision_pin_status(-1, -1, false), REV_OK);
        assert_eq!(revision_pin_status(10, 10, false), REV_OK);

        assert!(revision_source_limit_valid(10, 0));
        assert!(revision_source_limit_valid(-1, i64::MAX));
        assert!(!revision_source_limit_valid(i64::MIN, 1));
        assert!(!revision_source_limit_valid(10, -1));

        assert_eq!(read_fact_status(false, 999, 10), READ_FACT_ABSENT);
        assert_eq!(read_fact_status(true, 10, 10), READ_FACT_PRESENT);
        assert_eq!(read_fact_status(true, 11, 10), READ_FACT_ABSTAIN);
        assert!(read_budget_allowed(0));
        assert!(read_budget_allowed(128));
        assert!(!read_budget_allowed(129));
    }

    #[test]
    fn arena_geometry_and_half_selection() {
        assert_eq!(arena_payload_bytes(0), 0);
        assert_eq!(arena_payload_bytes(1), 1);
        assert_eq!(arena_payload_bytes(8), 1);
        assert_eq!(arena_payload_bytes(9), 2);
        assert_eq!(arena_payload_bytes(256), 32);
        assert_eq!(arena_payload_bytes(257), ARENA_INVALID_WIDTH);

        assert!(arena_payload_shape_valid(0, 0, 0xFF));
        assert!(arena_payload_shape_valid(3, 1, 0b0000_0111));
        assert!(!arena_payload_shape_valid(3, 1, 0b0000_1000));
        assert!(arena_payload_shape_valid(8, 1, 0xFF));
        assert!(!arena_payload_shape_valid(8, 2, 0));

        assert!(arena_slot_offset_valid(0));
        assert!(arena_slot_offset_valid(ARENA_MAX_SLOT_INDEX));
        assert!(!arena_slot_offset_valid(ARENA_MAX_SLOT_INDEX + 1));

        assert_eq!(arena_choose_half(false, 0, false, 0, true), HALF_NONE);
        assert_eq!(arena_choose_half(true, 5, false, 9, false), HALF_ZERO);
        assert_eq!(arena_choose_half(false, 9, true, 5, false), HALF_ONE);
        assert_eq!(arena_choose_half(true, 5, true, 6, false), HALF_ONE);
        assert_eq!(arena_choose_half(true, 6, true, 5, false), HALF_ZERO);
        assert_eq!(arena_choose_half(true, 5, true, 5, true), HALF_ZERO);
        assert_eq!(arena_choose_half(true, 5, true, 5, false), HALF_CONFLICT);
    }

    #[test]
    fn wake_demand_six_state_and_align64() {
        assert_eq!(wake_priority_cap(499, true, false), 499);
        assert_eq!(wake_priority_cap(500, true, false), 175);
        assert_eq!(wake_priority_cap(500, true, true), 174);
        assert_eq!(wake_priority_cap(8000, true, false), 2800);
        assert_eq!(wake_priority_cap(8000, false, false), 8000);
        assert_eq!(
            wake_priority_cap(u64::MAX, true, false),
            ((u128::from(u64::MAX) * 35) / 100) as u64
        );

        assert!(!demand_may_leave_hybrid(4));
        assert!(demand_may_leave_hybrid(5));

        let table = [[0, 1], [0, 2], [3, 4], [5, 4], [3, 4], [0, 1]];
        for s in 0..6u8 {
            for b in 0..2u8 {
                assert_eq!(six_state_step(s, b), table[s as usize][b as usize]);
            }
        }
        assert_eq!(six_state_step(6, 0), SIX_STATE_INVALID);
        assert_eq!(six_state_step(0, 2), SIX_STATE_INVALID);

        assert!(align64_valid(0));
        assert!(align64_valid(u64::MAX - 63));
        assert!(!align64_valid(u64::MAX - 62));
        assert_eq!(align64_rounded(0), 0);
        assert_eq!(align64_rounded(1), 64);
        assert_eq!(align64_rounded(64), 64);
        assert_eq!(align64_rounded(65), 128);
        assert_eq!(align64_rounded(u64::MAX), 0);
    }
}
