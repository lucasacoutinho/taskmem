use vstd::prelude::*;

use crate::folded::FoldedRegister;
use crate::shift::BitShiftRegister;
#[cfg(verus_keep_ghost)]
use crate::shift::MAX_REGISTER_BITS;

verus! {

/// No set bits occur beyond the `bits`-bit little-endian integer.
pub open spec fn high_bits_clear(limbs: Seq<u64>, bits: nat) -> bool {
    forall |k: nat| k >= bits ==> !#[trigger] BitShiftRegister::input_bit(limbs, k)
}

/// The sample bits in a stride-two payload are all zero.
pub open spec fn shifted_word_zero(limbs: Seq<u64>, width: u32) -> bool {
    forall |k: nat| k < width as nat ==> !#[trigger] BitShiftRegister::input_bit(limbs, k + 1)
}

/// The sample bits in a stride-two payload are all one (the two spare codes).
pub open spec fn shifted_word_one(limbs: Seq<u64>, width: u32) -> bool {
    forall |k: nat| k < width as nat ==> #[trigger] BitShiftRegister::input_bit(limbs, k + 1)
}

fn limb_at(limbs: &[u64], index: usize) -> (value: u64)
    ensures value == if index < limbs@.len() { limbs@[index as int] } else { 0u64 }
{
    if index < limbs.len() { limbs[index] } else { 0 }
}

/// Shift right once, treating missing input limbs as zero.
fn shift_right(limbs: &[u64], width: u32) -> (out: Vec<u64>)
    requires 2 <= width < MAX_REGISTER_BITS
    ensures
        out@.len() == BitShiftRegister::limb_count(width),
        forall |k: nat| k < width as nat ==>
            #[trigger] BitShiftRegister::input_bit(out@, k) == BitShiftRegister::input_bit(limbs@, k + 1),
{
    let count = ((width + 63) / 64) as usize;
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < count
        invariant
            2 <= width < MAX_REGISTER_BITS,
            count == BitShiftRegister::limb_count(width),
            i <= count,
            out@.len() == i,
            forall |j: int| 0 <= j < i ==>
                #[trigger] out@[j] == ((if j < limbs@.len() { limbs@[j] } else { 0u64 }) >> 1u64)
                    | ((if j + 1 < limbs@.len() { limbs@[j + 1] } else { 0u64 }) << 63u64),
        decreases count - i,
    {
        let current = limb_at(limbs, i);
        let next = limb_at(limbs, i + 1);
        out.push((current >> 1) | (next << 63));
        i += 1;
    }
    proof {
        assert forall |k: nat| k < width as nat implies
            #[trigger] BitShiftRegister::input_bit(out@, k) == BitShiftRegister::input_bit(limbs@, k + 1) by {
            let j = (k / 64) as int;
            let bit = (k % 64) as u64;
            let current: u64 = if j < limbs@.len() { limbs@[j] } else { 0u64 };
            let next: u64 = if j + 1 < limbs@.len() { limbs@[j + 1] } else { 0u64 };
            assert(j < out@.len());
            assert(out@[j] == ((current >> 1u64) | (next << 63u64)));
            assert(BitShiftRegister::input_bit(out@, k) == (((out@[j] >> bit) & 1u64) == 1u64));
            if bit == 63u64 {
                assert(((k + 1) / 64) as int == j + 1);
                assert(((k + 1) % 64) as u64 == 0u64);
                assert(((((current >> 1u64) | (next << 63u64)) >> 63u64) & 1u64)
                    == (next & 1u64)) by (bit_vector);
                if j + 1 >= limbs@.len() {
                    assert((0u64 >> 0u64) & 1u64 == 0u64) by (bit_vector);
                }
                assert(((next >> 0u64) & 1u64) == (next & 1u64)) by (bit_vector);
                assert(BitShiftRegister::input_bit(limbs@, k + 1) == (((next >> 0u64) & 1u64) == 1u64));
            } else {
                assert(((k + 1) / 64) as int == j);
                assert(((k + 1) % 64) as u64 == bit + 1u64);
                assert(((((current >> 1u64) | (next << 63u64)) >> bit) & 1u64)
                    == ((current >> (bit + 1u64)) & 1u64)) by (bit_vector)
                    requires bit < 63u64;
                if j >= limbs@.len() {
                    assert((0u64 >> (bit + 1u64)) & 1u64 == 0u64) by (bit_vector)
                        requires bit < 63u64;
                }
                assert(BitShiftRegister::input_bit(limbs@, k + 1) == (((current >> (bit + 1u64)) & 1u64) == 1u64));
            }
        }
    }
    out
}

fn all_ones(width: u32) -> (out: Vec<u64>)
    requires 2 <= width < MAX_REGISTER_BITS
    ensures forall |k: nat| k < width as nat ==> #[trigger] BitShiftRegister::input_bit(out@, k)
{
    let count = ((width + 63) / 64) as usize;
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < count
        invariant
            count == BitShiftRegister::limb_count(width),
            i <= count,
            out@.len() == i,
            forall |j: int| 0 <= j < i ==> #[trigger] out@[j] == u64::MAX,
        decreases count - i,
    {
        out.push(u64::MAX);
        i += 1;
    }
    proof {
        assert forall |k: nat| k < width as nat implies #[trigger] BitShiftRegister::input_bit(out@, k) by {
            let j = (k / 64) as int;
            let bit = (k % 64) as u64;
            assert(j < out@.len());
            assert(((u64::MAX >> bit) & 1u64) == 1u64) by (bit_vector)
                requires bit < 64u64;
        }
    }
    out
}

/// Decode a little-endian stride-two dense payload. The caller supplies a
/// canonical width-limited integer; absent limbs represent zero.
pub fn decode(limbs: &[u64], width: u32) -> (decoded: Option<FoldedRegister>)
    requires
        2 <= width < MAX_REGISTER_BITS,
        high_bits_clear(limbs@, width as nat + 1),
    ensures
        decoded.is_some() == !shifted_word_one(limbs@, width),
        decoded.is_some() ==> {
            let reg = decoded.unwrap();
            &&& reg.well_formed()
            &&& reg.width_spec() == width
            &&& reg.stride_spec() == 2
            &&& (if shifted_word_zero(limbs@, width) {
                &&& reg.wait_spec() == 0
                &&& forall |k: nat| k < width as nat ==>
                    #[trigger] reg.bit_spec(k) == BitShiftRegister::input_bit(limbs@, 0)
            } else {
                &&& reg.wait_spec() == if BitShiftRegister::input_bit(limbs@, 0) { 1u32 } else { 0u32 }
                &&& forall |k: nat| k < width as nat ==>
                    #[trigger] reg.bit_spec(k) == BitShiftRegister::input_bit(limbs@, k + 1)
            })
        },
{
    let lo = limb_at(limbs, 0);
    let wait = if (lo & 1u64) == 1u64 { 1u32 } else { 0u32 };
    let shifted = shift_right(limbs, width);
    let reg = FoldedRegister::new(&shifted, width, 2, wait);
    let uniform = reg.is_uniform();
    let bit = reg.bit_at(0);
    proof {
        assert((wait == 1) == BitShiftRegister::input_bit(limbs@, 0)) by {
            assert(BitShiftRegister::input_bit(limbs@, 0) == ((lo & 1u64) == 1u64)) by {
                if limbs@.len() == 0 {
                    assert(lo == 0u64);
                    assert((0u64 >> 0u64) & 1u64 == 0u64) by (bit_vector);
                    assert((0u64 & 1u64) == 0u64) by (bit_vector);
                } else {
                    assert(lo == limbs@[0]);
                    assert(((lo >> 0u64) & 1u64) == (lo & 1u64)) by (bit_vector);
                }
            }
            assert((wait == 1) == ((lo & 1u64) == 1u64));
        }
        assert forall |k: nat| k < width as nat implies
            #[trigger] reg.bit_spec(k) == BitShiftRegister::input_bit(limbs@, k + 1) by {
            assert(reg.bit_spec(k) == BitShiftRegister::input_bit(shifted@, k));
        }
        if uniform && bit {
            assert forall |k: nat| k < width as nat implies
                #[trigger] BitShiftRegister::input_bit(limbs@, k + 1) by {
                assert(reg.bit_spec(k) == reg.bit_spec(0));
            }
        }
        if shifted_word_one(limbs@, width) {
            assert(BitShiftRegister::input_bit(limbs@, 1));
            assert(reg.bit_spec(0));
            assert forall |k: nat| k < width as nat implies
                #[trigger] reg.bit_spec(k) == reg.bit_spec(0) by {
                assert(BitShiftRegister::input_bit(limbs@, k + 1));
            }
            assert(reg.uniform_spec());
        }
        assert((uniform && bit) == shifted_word_one(limbs@, width));
        if uniform && !bit {
            assert forall |k: nat| k < width as nat implies
                !#[trigger] BitShiftRegister::input_bit(limbs@, k + 1) by {
                assert(reg.bit_spec(k) == reg.bit_spec(0));
            }
        }
        if shifted_word_zero(limbs@, width) {
            assert(!BitShiftRegister::input_bit(limbs@, 1));
            assert(!reg.bit_spec(0));
            assert forall |k: nat| k < width as nat implies
                #[trigger] reg.bit_spec(k) == reg.bit_spec(0) by {
                assert(!BitShiftRegister::input_bit(limbs@, k + 1));
            }
            assert(reg.uniform_spec());
        }
        assert((uniform && !bit) == shifted_word_zero(limbs@, width));
    }
    if uniform && bit {
        None
    } else if uniform && wait == 1 {
        let ones = all_ones(width);
        let result = FoldedRegister::new(&ones, width, 2, 0);
        proof {
            assert forall |k: nat| k < width as nat implies #[trigger] result.bit_spec(k) by {
                assert(BitShiftRegister::input_bit(ones@, k));
            }
        }
        Some(result)
    } else {
        Some(reg)
    }
}

fn constant_payload(bit: bool) -> (out: Vec<u64>)
    ensures
        BitShiftRegister::input_bit(out@, 0) == bit,
        forall |k: nat| k >= 1 ==> !#[trigger] BitShiftRegister::input_bit(out@, k),
{
    let value = if bit { 1u64 } else { 0u64 };
    let out = vec![value];
    proof {
        assert(((value >> 0u64) & 1u64) == value) by (bit_vector)
            requires value <= 1u64;
        assert forall |k: nat| k >= 1 implies !#[trigger] BitShiftRegister::input_bit(out@, k) by {
            let j = (k / 64) as int;
            let offset = (k % 64) as u64;
            if j == 0 {
                assert(0 < offset < 64);
                assert(((value >> offset) & 1u64) == 0u64) by (bit_vector)
                    requires value <= 1u64, 0u64 < offset < 64u64;
            }
        }
    }
    out
}

/// Encode a canonical stride-two sampled register as a little-endian integer.
/// Constant words encode as 0 or 1; other words encode as `2 * word + wait`.
pub fn encode(reg: &FoldedRegister) -> (limbs: Vec<u64>)
    requires
        reg.well_formed(),
        reg.stride_spec() == 2,
        2 <= reg.width_spec() < MAX_REGISTER_BITS,
    ensures
        BitShiftRegister::input_bit(limbs@, 0) ==
            if reg.uniform_spec() { reg.bit_spec(0) } else { reg.wait_spec() == 1 },
        forall |k: nat| k < reg.width_spec() as nat ==>
            #[trigger] BitShiftRegister::input_bit(limbs@, k + 1) ==
                if reg.uniform_spec() { false } else { reg.bit_spec(k) },
        high_bits_clear(limbs@, reg.width_spec() as nat + 1),
{
    if reg.is_uniform() {
        constant_payload(reg.bit_at(0))
    } else {
        let width = reg.width();
        let mut shifted = BitShiftRegister::new(reg.limbs(), width + 1);
        proof {
            assert forall |k: nat| k < width as nat implies
                #[trigger] shifted.bit_spec(k) == reg.bit_spec(k) by {
                assert(shifted.bit_spec(k) == BitShiftRegister::input_bit(reg.limbs_spec(), k));
            }
        }
        let ghost before_push = shifted;
        shifted.push(reg.wait() == 1);
        let source = shifted.limbs();
        proof {
            assert(BitShiftRegister::input_bit(source@, 0) == (reg.wait_spec() == 1));
            assert forall |k: nat| k < width as nat implies
                #[trigger] BitShiftRegister::input_bit(source@, k + 1) == reg.bit_spec(k) by {
                assert(shifted.bit_spec(k + 1) == before_push.bit_spec(k));
                assert(before_push.bit_spec(k) == reg.bit_spec(k));
            }
        }
        let mut result = Vec::new();
        let mut i: usize = 0;
        while i < source.len()
            invariant
                i <= source@.len(),
                result@.len() == i,
                forall |j: int| 0 <= j < i ==> #[trigger] result@[j] == source@[j],
            decreases source.len() - i,
        {
            result.push(source[i]);
            i += 1;
        }
        assert(result@ =~= source@);
        result
    }
}

proof fn shifted_one_at(limbs: Seq<u64>, width: u32, k: nat)
    requires shifted_word_one(limbs, width), k < width as nat
    ensures BitShiftRegister::input_bit(limbs, k + 1)
{}

proof fn uniform_encoded_zero_at(reg: &FoldedRegister, limbs: Seq<u64>, k: nat)
    requires
        reg.uniform_spec(),
        k < reg.width_spec() as nat,
        forall |j: nat| j < reg.width_spec() as nat ==>
            #[trigger] BitShiftRegister::input_bit(limbs, j + 1) ==
                if reg.uniform_spec() { false } else { reg.bit_spec(j) },
    ensures !BitShiftRegister::input_bit(limbs, k + 1)
{}

/// A payload satisfying `encode`'s bit contract cannot be a spare code.
pub proof fn encoded_not_spare(reg: &FoldedRegister, limbs: Seq<u64>)
    requires
        reg.well_formed(),
        2 <= reg.width_spec() < MAX_REGISTER_BITS,
        forall |k: nat| k < reg.width_spec() as nat ==>
            #[trigger] BitShiftRegister::input_bit(limbs, k + 1) ==
                if reg.uniform_spec() { false } else { reg.bit_spec(k) },
    ensures !shifted_word_one(limbs, reg.width_spec()),
{
    if shifted_word_one(limbs, reg.width_spec()) {
        if reg.uniform_spec() {
            shifted_one_at(limbs, reg.width_spec(), 0);
            uniform_encoded_zero_at(reg, limbs, 0);
        } else {
            assert forall |k: nat| k < reg.width_spec() as nat implies
                #[trigger] reg.bit_spec(k) by {
                assert(BitShiftRegister::input_bit(limbs, k + 1));
            }
            assert(reg.bit_spec(0));
            assert forall |k: nat| k < reg.width_spec() as nat implies
                #[trigger] reg.bit_spec(k) == reg.bit_spec(0) by {
                assert(BitShiftRegister::input_bit(limbs, k + 1));
            }
            assert(reg.uniform_spec());
        }
    }
}

/// Encode and decode a valid register, preserving its sampled bits and wait.
#[cfg(verus_keep_ghost)]
pub fn round_trip(reg: &FoldedRegister) -> (decoded: FoldedRegister)
    requires
        reg.well_formed(),
        reg.stride_spec() == 2,
        2 <= reg.width_spec() < MAX_REGISTER_BITS,
    ensures
        decoded.well_formed(),
        decoded.width_spec() == reg.width_spec(),
        decoded.stride_spec() == reg.stride_spec(),
        decoded.wait_spec() == reg.wait_spec(),
        forall |k: nat| k < reg.width_spec() as nat ==>
            #[trigger] decoded.bit_spec(k) == reg.bit_spec(k),
{
    let payload = encode(reg);
    proof { encoded_not_spare(reg, payload@); }
    let decoded = decode(&payload, reg.width()).unwrap();
    proof {
        if reg.uniform_spec() {
            assert forall |k: nat| k < reg.width_spec() as nat implies
                !#[trigger] BitShiftRegister::input_bit(payload@, k + 1) by {}
            assert(shifted_word_zero(payload@, reg.width_spec()));
            assert(reg.wait_spec() == 0);
            assert forall |k: nat| k < reg.width_spec() as nat implies
                #[trigger] decoded.bit_spec(k) == reg.bit_spec(k) by {
                assert(reg.bit_spec(k) == reg.bit_spec(0));
            }
        } else {
            if shifted_word_zero(payload@, reg.width_spec()) {
                assert forall |k: nat| k < reg.width_spec() as nat implies
                    !#[trigger] reg.bit_spec(k) by {
                    assert(!BitShiftRegister::input_bit(payload@, k + 1));
                }
                assert(!reg.bit_spec(0));
                assert forall |k: nat| k < reg.width_spec() as nat implies
                    #[trigger] reg.bit_spec(k) == reg.bit_spec(0) by {
                    assert(!BitShiftRegister::input_bit(payload@, k + 1));
                }
                assert(reg.uniform_spec());
            }
            assert(!shifted_word_zero(payload@, reg.width_spec()));
            assert(reg.wait_spec() < 2);
        }
    }
    decoded
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    fn bit(limbs: &[u64], index: usize) -> bool {
        limbs
            .get(index / 64)
            .is_some_and(|limb| (limb >> (index % 64)) & 1 == 1)
    }

    #[test]
    fn exhaustive_small_payloads() {
        for width in 2u32..=8 {
            let limit = 1u64 << (width + 1);
            for code in 0..limit {
                let decoded = decode(&[code], width);
                if code >= limit - 2 {
                    assert_eq!(decoded, None, "width={width} code={code}");
                    continue;
                }
                let register = decoded.expect("valid dense code");
                let word = if code == 0 {
                    0
                } else if code == 1 {
                    (1u64 << width) - 1
                } else {
                    code >> 1
                };
                assert_eq!(
                    register.wait(),
                    if code <= 1 { 0 } else { (code & 1) as u32 }
                );
                for k in 0..width {
                    assert_eq!(register.bit_at(k), (word >> k) & 1 == 1);
                }
                assert_eq!(encode(&register), vec![code]);
            }
        }
    }

    #[test]
    fn dense_payloads_cross_limb_boundaries() {
        for width in [2u32, 3, 63, 64, 65, 127, 128, 129, 4095] {
            let words = ((width + 63) / 64) as usize;
            let samples = vec![0xaaaa_aaaa_aaaa_aaaau64; words];
            for wait in 0..2 {
                let register = FoldedRegister::new(&samples, width, 2, wait);
                let payload = encode(&register);
                assert_eq!(bit(&payload, 0), wait == 1);
                for k in 0..width as usize {
                    assert_eq!(
                        bit(&payload, k + 1),
                        bit(&samples, k),
                        "width={width} k={k}"
                    );
                }
                for k in (width as usize + 1)..payload.len() * 64 {
                    assert!(!bit(&payload, k), "width={width} k={k}");
                }
                assert_eq!(decode(&payload, width), Some(register));
            }
        }
    }

    #[test]
    fn constants_and_spare_codes() {
        for width in [2u32, 63, 64, 65, 4095] {
            let words = ((width + 63) / 64) as usize;
            for value in [false, true] {
                let initial = vec![if value { u64::MAX } else { 0 }; words];
                let register = FoldedRegister::new(&initial, width, 2, 1);
                assert_eq!(encode(&register), vec![u64::from(value)]);
                assert_eq!(decode(&[u64::from(value)], width), Some(register));
            }
            let mut spare = vec![u64::MAX; ((width + 1 + 63) / 64) as usize];
            let rem = (width + 1) % 64;
            if rem != 0 {
                let last = spare.len() - 1;
                spare[last] &= (1u64 << rem) - 1;
            }
            for low in 0..=1u64 {
                spare[0] = (spare[0] & !1) | low;
                assert_eq!(decode(&spare, width), None, "width={width} low={low}");
            }
        }
    }
}
