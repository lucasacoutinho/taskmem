use core::ops::ControlFlow;
use ephyra::{Gen, GenExt, Source, gens};
use taskmem::storage::arena::{self, HALF_SIZE, RECORD_SIZE, Slot};

#[derive(Clone, Debug)]
struct ArenaCase {
    bits: u32,
    slot: Slot,
}

fn draw_arena_case(source: &mut Source) -> ArenaCase {
    let bits = source.int(0u32..=256);
    let byte_len = bits.div_ceil(8) as usize;
    let mut payload = vec![0u8; byte_len];
    for byte in &mut payload {
        *byte = source.int(0u8..=255);
    }
    if !bits.is_multiple_of(8) && !payload.is_empty() {
        payload[0] &= (1u8 << (bits % 8)) - 1;
    }
    let mut receipt = [0u8; 12];
    for byte in &mut receipt {
        *byte = source.int(0u8..=255);
    }
    let generation = source.int(0u64..=u64::MAX);
    ArenaCase {
        bits,
        slot: Slot {
            generation,
            payload,
            receipt,
        },
    }
}

#[ephyra::generator(metrics = arena_case_metrics)]
fn arena_cases() -> impl Gen<Value = ArenaCase> {
    draw_arena_case
        .with_shrink(|case, visit| {
            if case.bits > 0 {
                let smaller_bits = case.bits / 2;
                let byte_len = smaller_bits.div_ceil(8) as usize;
                let mut payload = vec![0u8; byte_len];
                let copy = byte_len.min(case.slot.payload.len());
                payload[..copy].copy_from_slice(&case.slot.payload[..copy]);
                if smaller_bits % 8 != 0 && !payload.is_empty() {
                    payload[0] &= (1u8 << (smaller_bits % 8)) - 1;
                }
                visit(ArenaCase {
                    bits: smaller_bits,
                    slot: Slot {
                        generation: case.slot.generation,
                        payload,
                        receipt: case.slot.receipt,
                    },
                })?;
            }
            if case.slot.generation > 0 {
                let mut next = case.clone();
                next.slot.generation /= 2;
                visit(next)?;
            }
            ControlFlow::Continue(())
        })
        .with_mutate(|case, source| {
            let mut next = case.clone();
            if source.bool() {
                next.slot.generation = next.slot.generation.wrapping_add(1);
            } else if !next.slot.payload.is_empty() {
                let idx = source.int(0..next.slot.payload.len());
                next.slot.payload[idx] ^= 1;
                if next.bits % 8 != 0 {
                    next.slot.payload[0] &= (1u8 << (next.bits % 8)) - 1;
                }
            } else {
                next.slot.receipt[0] ^= 1;
            }
            next
        })
}

fn arena_case_metrics(case: &ArenaCase, _: usize) -> Vec<(&'static str, f64)> {
    vec![
        ("bits", f64::from(case.bits)),
        ("zero_bits", f64::from(case.bits == 0)),
        ("unaligned_bits", f64::from(!case.bits.is_multiple_of(8))),
    ]
}

#[ephyra::test(config = crate::coverage_for("taskmem"))]
fn arena_encode_decode_roundtrips_and_detects_single_bit_flips(
    #[ephyra(gen = arena_cases())] case: ArenaCase,
    #[ephyra(gen = gens::int(0usize..HALF_SIZE))] flip_byte: usize,
    #[ephyra(gen = gens::int(0u8..8))] flip_bit: u8,
) {
    let encoded = arena::encode(case.bits, &case.slot).unwrap();
    assert_eq!(
        arena::decode(case.bits, &encoded).as_ref(),
        Some(&case.slot)
    );

    let mut damaged = encoded;
    damaged[flip_byte] ^= 1u8 << flip_bit;
    assert_eq!(arena::decode(case.bits, &damaged), None);

    let mut record = [0u8; RECORD_SIZE];
    record[..HALF_SIZE].copy_from_slice(&encoded);
    record[HALF_SIZE..].copy_from_slice(&damaged);
    let selected = arena::select(case.bits, &record).unwrap();
    assert_eq!(selected.half, 0);
    assert_eq!(selected.slot, case.slot);
}

#[ephyra::test(config = crate::coverage_for("taskmem"))]
fn arena_select_advances_monotonically_and_rejects_same_gen_conflict(
    #[ephyra(gen = arena_cases())] case: ArenaCase,
    swap_halves: bool,
) {
    let h0 = arena::encode(case.bits, &case.slot).unwrap();
    let mut successor = case.slot.clone();
    successor.generation = case.slot.generation.saturating_add(1);
    successor.receipt[0] ^= 0xA5;
    let h1 = arena::encode(case.bits, &successor).unwrap();

    let mut record = [0u8; RECORD_SIZE];
    if swap_halves {
        record[..HALF_SIZE].copy_from_slice(&h1);
        record[HALF_SIZE..].copy_from_slice(&h0);
    } else {
        record[..HALF_SIZE].copy_from_slice(&h0);
        record[HALF_SIZE..].copy_from_slice(&h1);
    }

    if successor.generation > case.slot.generation {
        let selected = arena::select(case.bits, &record).unwrap();
        assert_eq!(selected.slot, successor);
        assert_eq!(selected.half, usize::from(!swap_halves));
    } else {
        // u64::MAX saturation creates equal generations with differing receipts -> conflict!
        assert!(arena::select(case.bits, &record).is_err());
    }

    // Identical halves at the same generation are accepted without conflict.
    let mut identical = [0u8; RECORD_SIZE];
    identical[..HALF_SIZE].copy_from_slice(&h0);
    identical[HALF_SIZE..].copy_from_slice(&h0);
    let selected = arena::select(case.bits, &identical).unwrap();
    assert_eq!(selected.half, 0);
    assert_eq!(selected.slot, case.slot);
}
