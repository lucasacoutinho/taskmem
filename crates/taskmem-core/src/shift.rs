use vstd::prelude::*;

verus! {

/// Maximum supported bit width of a TaskMem binary shift register (`src/math/register.rs`).
pub const MAX_REGISTER_BITS: u32 = 4_096;

/// Fixed-width limb-backed bit shift register (`src/math/register.rs::Shift`).
/// Bit 0 is the newest bit; `push(bit)` shifts every bit up by one and masks at `width`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BitShiftRegister {
    limbs: Vec<u64>,
    width: u32,
}

impl BitShiftRegister {
    pub closed spec fn width_spec(&self) -> u32 {
        self.width
    }

    pub closed spec fn limbs_spec(&self) -> Seq<u64> {
        self.limbs@
    }

    pub open spec fn limb_count(width: u32) -> nat {
        ((width as nat) + 63) / 64
    }

    pub closed spec fn well_formed(&self) -> bool {
        let w = self.width as nat;
        let count = Self::limb_count(self.width);
        &&& self.width <= MAX_REGISTER_BITS
        &&& self.limbs@.len() == count
        &&& (w % 64 == 0 || (self.limbs@[count as int - 1] >> ((w % 64) as u64)) == 0)
    }

    pub closed spec fn bit_spec(&self, idx: nat) -> bool
        recommends self.well_formed(), idx < self.width_spec() as nat
    {
        let limb_idx = (idx / 64) as int;
        let bit_idx = (idx % 64) as u64;
        ((self.limbs@[limb_idx] >> bit_idx) & 1u64) == 1u64
    }

    /// Creates a register of width `width` initialized from `initial_limbs`, masking bits `>= width`.
    pub fn new(initial_limbs: &[u64], width: u32) -> (reg: Self)
        requires width <= MAX_REGISTER_BITS
        ensures
            reg.well_formed(),
            reg.width_spec() == width,
    {
        let count = ((width + 63) / 64) as usize;
        let mut limbs: Vec<u64> = Vec::new();
        let mut i: usize = 0;
        while i < count
            invariant
                i <= count,
                count == Self::limb_count(width),
                limbs@.len() == i,
            decreases count - i,
        {
            if i < initial_limbs.len() {
                limbs.push(initial_limbs[i]);
            } else {
                limbs.push(0);
            }
            i += 1;
        }
        let mut reg = Self { limbs, width };
        reg.apply_mask();
        reg
    }

    pub open spec fn low_mask(rem: u32) -> u64 {
        sub(1u64 << (rem as u64), 1u64)
    }

    fn apply_mask(&mut self)
        requires
            old(self).width <= MAX_REGISTER_BITS,
            old(self).limbs@.len() == Self::limb_count(old(self).width),
        ensures
            final(self).well_formed(),
            final(self).width_spec() == old(self).width,
            final(self).limbs@.len() == old(self).limbs@.len(),
            forall |j: int| 0 <= j < (final(self).limbs@.len() - 1) ==> final(self).limbs@[j] == old(self).limbs@[j],
            final(self).width % 64 == 0 ==> final(self).limbs@ == old(self).limbs@,
            final(self).width % 64 != 0 ==>
                final(self).limbs@[final(self).limbs@.len() - 1]
                    == (old(self).limbs@[final(self).limbs@.len() - 1] & Self::low_mask(final(self).width % 64)),
    {
        let rem = self.width % 64;
        if rem != 0 {
            let last_idx = self.limbs.len() - 1;
            let val = self.limbs[last_idx];
            assert((1u64 << (rem as u64)) >= 1u64) by (bit_vector)
                requires 0u32 < rem, rem < 64u32;
            let mask = (1u64 << (rem as u64)) - 1u64;
            let masked = val & mask;
            self.limbs.set(last_idx, masked);
            assert(((val & sub(1u64 << (rem as u64), 1u64)) >> (rem as u64)) == 0u64) by (bit_vector)
                requires 0u32 < rem, rem < 64u32;
        }
    }

    pub fn width(&self) -> (w: u32)
        ensures w == self.width_spec()
    {
        self.width
    }

    pub fn limbs(&self) -> (limbs: &[u64])
        ensures limbs@ == self.limbs_spec()
    {
        &self.limbs
    }

    /// Reads bit `idx` (`0 <= idx < width`).
    pub fn bit_at(&self, idx: u32) -> (bit: bool)
        requires
            self.well_formed(),
            idx < self.width_spec(),
        ensures
            bit == self.bit_spec(idx as nat),
    {
        let limb_idx = (idx / 64) as usize;
        let bit_idx = (idx % 64) as u64;
        ((self.limbs[limb_idx] >> bit_idx) & 1u64) == 1u64
    }

    /// Reads bit `width - 1` (the bit dropped on the next `push`), or `false` if `width == 0`.
    pub fn top(&self) -> (bit: bool)
        requires self.well_formed()
        ensures
            self.width_spec() == 0 ==> !bit,
            self.width_spec() > 0 ==> bit == self.bit_spec((self.width_spec() - 1) as nat),
    {
        if self.width == 0 {
            return false;
        }
        self.bit_at(self.width - 1)
    }

    /// Shifts all bits left by 1, inserts `bit` at bit 0, and masks bits `>= width`.
    pub fn push(&mut self, bit: bool)
        requires old(self).well_formed()
        ensures
            final(self).well_formed(),
            final(self).width_spec() == old(self).width_spec(),
            final(self).width_spec() > 0 ==> final(self).bit_spec(0) == bit,
            forall |k: nat| k + 1 < final(self).width_spec() as nat ==>
                final(self).bit_spec(k + 1) == old(self).bit_spec(k),
    {
        let len = self.limbs.len();
        let mut carry: u64 = if bit { 1u64 } else { 0u64 };
        let mut i: usize = 0;
        while i < len
            invariant
                i <= len,
                self.width == old(self).width,
                self.width <= MAX_REGISTER_BITS,
                len == Self::limb_count(self.width),
                self.limbs@.len() == len,
                old(self).limbs@.len() == len,
                carry <= 1u64,
                i == 0 ==> carry == (if bit { 1u64 } else { 0u64 }),
                i > 0 ==> carry == (old(self).limbs@[i as int - 1] >> 63u64),
                forall |j: int| i <= j < len ==> self.limbs@[j] == old(self).limbs@[j],
                forall |j: int| 0 <= j < i ==>
                    (#[trigger] self.limbs@[j]) == ((old(self).limbs@[j] << 1u64)
                        | (if j == 0 { if bit { 1u64 } else { 0u64 } } else { old(self).limbs@[j - 1] >> 63u64 })),
            decreases len - i,
        {
            let cur = self.limbs[i];
            let next_carry = cur >> 63u64;
            let shifted = (cur << 1u64) | carry;
            self.limbs.set(i, shifted);
            carry = next_carry;
            assert((cur >> 63u64) <= 1u64) by (bit_vector);
            i += 1;
        }
        let ghost pre_mask = self.limbs@;
        self.apply_mask();

        proof {
            if self.width > 0 {
                let b0: u64 = if bit { 1u64 } else { 0u64 };
                let rem = self.width % 64;
                let w0 = old(self).limbs@[0];
                let s0 = (w0 << 1u64) | b0;
                assert(pre_mask[0] == s0);
                if len == 1 && rem != 0 {
                    assert(self.limbs@[0] == (s0 & Self::low_mask(rem)));
                    assert((((((w0 << 1u64) | b0) & sub(1u64 << (rem as u64), 1u64)) >> 0u64) & 1u64) == b0) by (bit_vector)
                        requires 0u32 < rem, rem < 64u32, b0 <= 1u64;
                } else {
                    assert(self.limbs@[0] == s0);
                    assert(((((w0 << 1u64) | b0) >> 0u64) & 1u64) == b0) by (bit_vector)
                        requires b0 <= 1u64;
                }
            }
            assert forall |k: nat| k + 1 < self.width as nat implies
                self.bit_spec(k + 1) == old(self).bit_spec(k) by {
                let dst_limb = ((k + 1) / 64) as int;
                let dst_bit = ((k + 1) % 64) as u64;
                let src_limb = (k / 64) as int;
                let src_bit = (k % 64) as u64;
                let rem = self.width % 64;
                let cur_old = old(self).limbs@[dst_limb];
                let prev_val: u64 = if dst_limb > 0 {
                    old(self).limbs@[dst_limb - 1]
                } else {
                    0u64
                };
                let c_in: u64 = if dst_limb == 0 {
                    if bit { 1u64 } else { 0u64 }
                } else {
                    prev_val >> 63u64
                };
                assert(pre_mask[dst_limb] == ((cur_old << 1u64) | c_in));
                if dst_limb > 0 {
                    assert((prev_val >> 63u64) <= 1u64) by (bit_vector);
                }
                assert(c_in <= 1u64);
                if dst_limb == len - 1 && rem != 0 {
                    assert(dst_bit < (rem as u64));
                    let pm: u64 = pre_mask[dst_limb];
                    assert(self.limbs@[dst_limb] == (pm & Self::low_mask(rem)));
                    assert((((pm & sub(1u64 << (rem as u64), 1u64)) >> dst_bit) & 1u64)
                        == ((pm >> dst_bit) & 1u64)) by (bit_vector)
                        requires dst_bit < (rem as u64), rem < 64u32;
                } else {
                    assert(self.limbs@[dst_limb] == pre_mask[dst_limb]);
                }
                if dst_bit == 0 {
                    assert(dst_limb == src_limb + 1);
                    assert(src_bit == 63);
                    let prev_old = old(self).limbs@[src_limb];
                    assert(c_in == (prev_old >> 63u64));
                    assert((((((cur_old << 1u64) | (prev_old >> 63u64)) >> 0u64) & 1u64))
                        == ((prev_old >> 63u64) & 1u64)) by (bit_vector);
                } else {
                    assert(dst_limb == src_limb);
                    assert(dst_bit == src_bit + 1);
                    assert((((((cur_old << 1u64) | c_in) >> (src_bit + 1u64)) & 1u64))
                        == ((cur_old >> src_bit) & 1u64)) by (bit_vector)
                        requires src_bit < 63u64, c_in <= 1u64;
                }
            };
        }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shift_across_limb_boundary_and_mask() {
        let mut reg = BitShiftRegister::new(&[], 65);
        assert!(!reg.top());
        reg.push(true);
        for _ in 0..63 {
            reg.push(false);
        }
        assert!(!reg.top());
        assert!(reg.bit_at(63));
        reg.push(false);
        assert!(reg.top());
        assert!(reg.bit_at(64));
        reg.push(true);
        assert!(!reg.top());
        assert!(reg.bit_at(0));
        assert_eq!(reg.limbs()[1], 0);
    }
}
