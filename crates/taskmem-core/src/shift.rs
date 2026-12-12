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

    /// The bit supplied by the caller, treating absent limbs as zero.
    pub open spec fn input_bit(input: Seq<u64>, idx: nat) -> bool {
        let limb_idx = (idx / 64) as int;
        let bit_idx = (idx % 64) as u64;
        limb_idx < input.len() && ((input[limb_idx] >> bit_idx) & 1u64) == 1u64
    }

    /// A word is uniform exactly when every represented bit equals bit zero.
    pub open spec fn uniform_spec(&self) -> bool {
        self.width_spec() > 0
            && (forall |k: nat| k < self.width_spec() as nat ==>
                #[trigger] self.bit_spec(k) == self.bit_spec(0))
    }

    /// Creates a register of width `width` initialized from `initial_limbs`, masking bits `>= width`.
    pub fn new(initial_limbs: &[u64], width: u32) -> (reg: Self)
        requires width <= MAX_REGISTER_BITS
        ensures
            reg.well_formed(),
            reg.width_spec() == width,
            forall |k: nat| k < width as nat ==>
                #[trigger] reg.bit_spec(k) == Self::input_bit(initial_limbs@, k),
    {
        let count = ((width + 63) / 64) as usize;
        let mut limbs: Vec<u64> = Vec::new();
        let mut i: usize = 0;
        while i < count
            invariant
                i <= count,
                count == Self::limb_count(width),
                limbs@.len() == i,
                forall |j: int| 0 <= j < i ==>
                    #[trigger] limbs@[j] == if j < initial_limbs@.len() {
                        initial_limbs@[j]
                    } else {
                        0u64
                    },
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
        let ghost unmasked = reg.limbs@;
        reg.apply_mask();
        proof {
            assert forall |k: nat| k < width as nat implies
                #[trigger] reg.bit_spec(k) == Self::input_bit(initial_limbs@, k) by {
                let j = (k / 64) as int;
                let offset = (k % 64) as u64;
                let value = if j < initial_limbs@.len() { initial_limbs@[j] } else { 0u64 };
                assert(unmasked[j] == value);
                if j == count - 1 && width % 64 != 0 {
                    assert(offset < ((width % 64) as u64));
                    assert(reg.limbs@[j] == (value & Self::low_mask(width % 64)));
                    assert(((((value & sub(1u64 << ((width % 64) as u64), 1u64)) >> offset) & 1u64))
                        == ((value >> offset) & 1u64)) by (bit_vector)
                        requires offset < ((width % 64) as u64), width % 64 < 64u32;
                } else {
                    assert(reg.limbs@[j] == value);
                }
                assert(((reg.limbs@[j] >> offset) & 1u64) == ((value >> offset) & 1u64));
                assert(reg.bit_spec(k) == (((reg.limbs@[j] >> offset) & 1u64) == 1u64));
                if j < initial_limbs@.len() {
                    assert(Self::input_bit(initial_limbs@, k)
                        == (((value >> offset) & 1u64) == 1u64));
                } else {
                    assert(((value >> offset) & 1u64) == 0u64) by (bit_vector)
                        requires value == 0u64;
                    assert(!Self::input_bit(initial_limbs@, k));
                }
            }
        }
        reg
    }

    pub open spec fn low_mask(rem: u32) -> u64 {
        sub(1u64 << (rem as u64), 1u64)
    }

    spec fn uniform_limb(width: u32, one: bool, index: nat) -> u64 {
        if !one {
            0u64
        } else if width % 64 != 0 && index + 1 == Self::limb_count(width) {
            Self::low_mask(width % 64)
        } else {
            u64::MAX
        }
    }

    spec fn limb_bit(word: u64, offset: u32) -> bool {
        ((word >> (offset as u64)) & 1u64) == 1u64
    }

    proof fn equal_low_bits(x: u64, y: u64, count: u32)
        requires
            count <= 63,
            forall |i: u32| i < count ==>
                #[trigger] Self::limb_bit(x, i) == Self::limb_bit(y, i),
        ensures x & Self::low_mask(count) == y & Self::low_mask(count),
        decreases count,
    {
        if count == 0 {
            assert(x & Self::low_mask(count) == y & Self::low_mask(count)) by (bit_vector)
                requires count == 0u32;
        } else {
            Self::equal_low_bits(x, y, (count - 1) as u32);
            let previous = (count - 1) as u32;
            assert(Self::limb_bit(x, previous) == Self::limb_bit(y, previous));
            assert(x & Self::low_mask(count) == y & Self::low_mask(count)) by (bit_vector)
                requires
                    0u32 < count, count <= 63u32,
                    x & sub(1u64 << ((count - 1) as u64), 1u64)
                        == y & sub(1u64 << ((count - 1) as u64), 1u64),
                    (((x >> ((count - 1) as u64)) & 1u64) == 1u64)
                        == (((y >> ((count - 1) as u64)) & 1u64) == 1u64);
        }
    }

    proof fn equal_all_bits(x: u64, y: u64)
        requires forall |i: u32| i < 64 ==>
            #[trigger] Self::limb_bit(x, i) == Self::limb_bit(y, i),
        ensures x == y,
    {
        Self::equal_low_bits(x, y, 63);
        assert(Self::limb_bit(x, 63) == Self::limb_bit(y, 63));
        assert(x == y) by (bit_vector)
            requires
                x & sub(1u64 << 63u64, 1u64) == y & sub(1u64 << 63u64, 1u64),
                (((x >> 63u64) & 1u64) == 1u64) == (((y >> 63u64) & 1u64) == 1u64);
    }

    proof fn uniform_limb_matches(&self, index: nat)
        requires
            self.well_formed(),
            self.width_spec() > 0,
            self.uniform_spec(),
            index < self.limbs@.len(),
        ensures self.limbs@[index as int] == Self::uniform_limb(self.width, self.bit_spec(0), index),
    {
        let x = self.limbs@[index as int];
        let one = self.bit_spec(0);
        let y = Self::uniform_limb(self.width, one, index);
        let rem = self.width % 64;
        assert forall |offset: u32| offset < 64 implies
            #[trigger] Self::limb_bit(x, offset) == Self::limb_bit(y, offset) by {
            let k = index * 64 + offset as nat;
            if k < self.width as nat {
                assert(k / 64 == index);
                assert(k % 64 == offset);
                assert(self.bit_spec(k) == one);
                assert(self.bit_spec(k) == Self::limb_bit(x, offset));
                if !one {
                    assert(y == 0u64);
                    assert((y >> (offset as u64)) == 0u64) by (bit_vector)
                        requires y == 0u64;
                    assert(!Self::limb_bit(y, offset)) by (bit_vector)
                        requires y == 0u64;
                } else if rem != 0 && index + 1 == Self::limb_count(self.width) {
                    assert(offset < rem);
                    assert(y == Self::low_mask(rem));
                    assert(((y >> (offset as u64)) & 1u64) == 1u64) by (bit_vector)
                        requires offset < rem, rem < 64u32,
                            y == sub(1u64 << (rem as u64), 1u64);
                    assert(Self::limb_bit(y, offset));
                } else {
                    assert(y == u64::MAX);
                    assert(((y >> (offset as u64)) & 1u64) == 1u64) by (bit_vector)
                        requires offset < 64u32, y == u64::MAX;
                    assert(Self::limb_bit(y, offset));
                }
                assert(Self::limb_bit(y, offset) == one);
            } else {
                assert(rem != 0);
                assert(index + 1 == Self::limb_count(self.width));
                assert(offset >= rem);
                assert((x >> (rem as u64)) == 0);
                assert((x >> (offset as u64)) == 0u64) by (bit_vector)
                    requires (x >> (rem as u64)) == 0,
                        rem <= offset, offset < 64u32;
                assert((y >> (offset as u64)) == 0u64) by (bit_vector)
                    requires rem <= offset, offset < 64u32,
                        y == 0u64 || y == sub(1u64 << (rem as u64), 1u64);
                assert(!Self::limb_bit(x, offset)) by (bit_vector)
                    requires (x >> (offset as u64)) == 0u64;
                assert(!Self::limb_bit(y, offset)) by (bit_vector)
                    requires (y >> (offset as u64)) == 0u64;
            }
        }
        Self::equal_all_bits(x, y);
    }

    /// Tests uniformity using at most one comparison per limb.
    pub fn is_uniform(&self) -> (uniform: bool)
        requires self.well_formed(), self.width_spec() > 0
        ensures uniform == self.uniform_spec()
    {
        let one = self.bit_at(0);
        let rem = self.width % 64;
        let len = self.limbs.len();
        let mut i: usize = 0;
        while i < len
            invariant
                self.well_formed(),
                self.width_spec() > 0,
                i <= len,
                len == self.limbs@.len(),
                one == self.bit_spec(0),
                rem == self.width % 64,
                forall |j: nat| j < i ==>
                    #[trigger] self.limbs@[j as int] == Self::uniform_limb(self.width, one, j),
            decreases len - i,
        {
            let expected = if !one {
                0u64
            } else if rem != 0 && i + 1 == len {
                assert((1u64 << (rem as u64)) >= 1u64) by (bit_vector)
                    requires 0u32 < rem, rem < 64u32;
                (1u64 << (rem as u64)) - 1u64
            } else {
                u64::MAX
            };
            assert(expected == Self::uniform_limb(self.width, one, i as nat));
            if self.limbs[i] != expected {
                proof {
                    if self.uniform_spec() {
                        self.uniform_limb_matches(i as nat);
                        assert(false);
                    }
                }
                return false;
            }
            i += 1;
        }
        proof {
            assert forall |k: nat| k < self.width as nat implies
                #[trigger] self.bit_spec(k) == self.bit_spec(0) by {
                let j = (k / 64) as nat;
                let offset = (k % 64) as u32;
                assert(j < len);
                assert(self.limbs@[j as int] == Self::uniform_limb(self.width, one, j));
                let value = self.limbs@[j as int];
                assert(self.bit_spec(k) == Self::limb_bit(value, offset));
                if one {
                    if rem != 0 && j + 1 == Self::limb_count(self.width) {
                        assert(offset < rem);
                        assert(value == Self::low_mask(rem));
                        assert(Self::limb_bit(value, offset)) by (bit_vector)
                            requires offset < rem, rem < 64u32,
                                value == sub(1u64 << (rem as u64), 1u64);
                    } else {
                        assert(value == u64::MAX);
                        assert(Self::limb_bit(value, offset)) by (bit_vector)
                            requires offset < 64u32, value == u64::MAX;
                    }
                } else {
                    assert(value == 0u64);
                    assert(!Self::limb_bit(value, offset)) by (bit_vector)
                        requires value == 0u64;
                }
            }
        }
        true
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
        ensures
            limbs@ == self.limbs_spec(),
            self.well_formed() ==> (forall |k: nat| k < self.width_spec() as nat ==>
                Self::input_bit(limbs@, k) == #[trigger] self.bit_spec(k)),
            self.well_formed() ==> (forall |k: nat| k >= self.width_spec() as nat ==>
                !#[trigger] Self::input_bit(limbs@, k)),
            self.well_formed() ==> limbs@.len() == Self::limb_count(self.width_spec()),
            self.well_formed() && self.width_spec() % 64 != 0 ==>
                limbs@[limbs@.len() - 1] >> ((self.width_spec() % 64) as u64) == 0,
    {
        proof {
            if self.well_formed() {
                assert forall |k: nat| k < self.width_spec() as nat implies
                    Self::input_bit(self.limbs@, k) == #[trigger] self.bit_spec(k) by {
                    let j = (k / 64) as int;
                    assert(j < self.limbs@.len());
                }
                assert forall |k: nat| k >= self.width_spec() as nat implies
                    !#[trigger] Self::input_bit(self.limbs@, k) by {
                    let j = (k / 64) as int;
                    let offset = (k % 64) as u64;
                    if j < self.limbs@.len() {
                        let rem = self.width % 64;
                        assert(rem != 0);
                        assert(j == self.limbs@.len() - 1);
                        assert(offset >= rem as u64);
                        let val = self.limbs@[j];
                        assert((val >> (rem as u64)) == 0);
                        assert((val >> offset) == 0) by (bit_vector)
                            requires (val >> (rem as u64)) == 0,
                                rem as u64 <= offset, offset < 64u64;
                        assert(((val >> offset) & 1u64) != 1u64) by (bit_vector)
                            requires (val >> offset) == 0u64;
                    }
                }
            }
        }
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
