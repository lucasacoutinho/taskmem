use vstd::prelude::*;

use crate::shift::BitShiftRegister;
#[cfg(verus_keep_ghost)]
use crate::shift::MAX_REGISTER_BITS;

verus! {

/// Sampled shift register with a countdown that is folded away for constant words.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FoldedRegister {
    word: BitShiftRegister,
    stride: u32,
    wait: u32,
}

impl FoldedRegister {
    pub closed spec fn width_spec(&self) -> u32 { self.word.width_spec() }
    pub closed spec fn stride_spec(&self) -> u32 { self.stride }
    pub closed spec fn wait_spec(&self) -> u32 { self.wait }
    pub closed spec fn limbs_spec(&self) -> Seq<u64> { self.word.limbs_spec() }

    pub closed spec fn bit_spec(&self, idx: nat) -> bool {
        self.word.bit_spec(idx)
    }

    pub open spec fn uniform_spec(&self) -> bool {
        self.width_spec() > 0 &&
            (forall |k: nat| k < self.width_spec() as nat ==>
                #[trigger] self.bit_spec(k) == self.bit_spec(0))
    }

    pub closed spec fn word_valid(&self) -> bool {
        self.word.well_formed()
    }

    pub open spec fn well_formed(&self) -> bool {
        &&& self.word_valid()
        &&& 1 <= self.width_spec() <= MAX_REGISTER_BITS
        &&& 1 <= self.stride_spec() <= MAX_REGISTER_BITS
        &&& self.wait_spec() < self.stride_spec()
        &&& self.uniform_spec() ==> self.wait_spec() == 0
    }

    proof fn uniform_agrees(&self)
        requires self.word.well_formed(), self.width_spec() > 0
        ensures self.uniform_spec() == self.word.uniform_spec()
    {
        if self.uniform_spec() {
            assert forall |k: nat| k < self.width_spec() as nat implies
                #[trigger] self.word.bit_spec(k) == self.word.bit_spec(0) by {
                assert(self.bit_spec(k) == self.bit_spec(0));
            }
            assert(self.word.uniform_spec());
        }
        if self.word.uniform_spec() {
            assert forall |k: nat| k < self.width_spec() as nat implies
                #[trigger] self.bit_spec(k) == self.bit_spec(0) by {
                assert(self.word.bit_spec(k) == self.word.bit_spec(0));
            }
            assert(self.uniform_spec());
        }
    }

    /// Imports little-endian limbs, padding missing limbs with zero and masking the top limb.
    pub fn new(initial_limbs: &[u64], width: u32, stride: u32, wait: u32) -> (reg: Self)
        requires
            1 <= width <= MAX_REGISTER_BITS,
            1 <= stride <= MAX_REGISTER_BITS,
            wait < stride,
        ensures
            reg.well_formed(),
            reg.width_spec() == width,
            reg.stride_spec() == stride,
            reg.wait_spec() == if reg.uniform_spec() { 0 } else { wait },
            forall |k: nat| k < width as nat ==>
                #[trigger] reg.bit_spec(k) == BitShiftRegister::input_bit(initial_limbs@, k),
    {
        let word = BitShiftRegister::new(initial_limbs, width);
        let uniform = word.is_uniform();
        let reg = Self { word, stride, wait: if uniform { 0 } else { wait } };
        proof { reg.uniform_agrees(); }
        reg
    }

    /// Advances the sampler by one input bit.
    pub fn push(&mut self, bit: bool)
        requires old(self).well_formed()
        ensures
            final(self).well_formed(),
            final(self).width_spec() == old(self).width_spec(),
            final(self).stride_spec() == old(self).stride_spec(),
            old(self).wait_spec() == 0 ==> final(self).bit_spec(0) == bit,
            forall |k: nat| old(self).wait_spec() == 0 && k + 1 < old(self).width_spec() as nat ==>
                #[trigger] final(self).bit_spec(k + 1) == old(self).bit_spec(k),
            old(self).wait_spec() != 0 ==> final(self).limbs_spec() == old(self).limbs_spec(),
            forall |k: nat| old(self).wait_spec() != 0 && k < old(self).width_spec() as nat ==>
                #[trigger] final(self).bit_spec(k) == old(self).bit_spec(k),
            old(self).wait_spec() != 0 ==> final(self).wait_spec() == old(self).wait_spec() - 1,
            old(self).wait_spec() == 0 ==> final(self).wait_spec() ==
                if final(self).uniform_spec() { 0 } else { old(self).stride_spec() - 1 },
    {
        if self.wait == 0 {
            self.word.push(bit);
            let uniform = self.word.is_uniform();
            if uniform {
                self.wait = 0;
            } else {
                self.wait = self.stride - 1;
            }
            proof { self.uniform_agrees(); }
        } else {
            proof {
                self.uniform_agrees();
                assert(!self.uniform_spec());
                assert(!self.word.uniform_spec());
            }
            self.wait -= 1;
            proof { self.uniform_agrees(); }
        }
    }

    /// Returns the bit selected at an age within the sampler's supported horizon.
    pub fn label(&self, age: u32) -> (bit: bool)
        requires
            self.well_formed(),
            age as nat <= (self.width_spec() as nat - 1) * self.stride_spec() as nat,
        ensures
            bit == self.bit_spec(((age as nat + self.wait_spec() as nat) / self.stride_spec() as nat) as nat),
    {
        proof {
            let w = self.width_spec() as int;
            let s = self.stride_spec() as int;
            let q = self.wait_spec() as int;
            let a = age as int;
            assert(a <= (w - 1) * s);
            assert((w - 1) * s <= 4095 * 4096) by (nonlinear_arith)
                requires 1 <= w <= 4096, 1 <= s <= 4096;
            assert(a + q <= u32::MAX as int) by (nonlinear_arith)
                requires a <= (w - 1) * s, (w - 1) * s <= 4095 * 4096,
                    0 <= q < s, s <= 4096;
            assert(a + q < s * w) by (nonlinear_arith)
                requires a <= (w - 1) * s, q < s;
            vstd::arithmetic::div_mod::lemma_multiply_divide_lt(a + q, s, w);
        }
        let index = (age + self.wait) / self.stride;
        self.word.bit_at(index)
    }

    pub fn bit_at(&self, index: u32) -> (bit: bool)
        requires self.well_formed(), index < self.width_spec()
        ensures bit == self.bit_spec(index as nat)
    {
        self.word.bit_at(index)
    }

    pub fn is_uniform(&self) -> (uniform: bool)
        requires self.well_formed()
        ensures uniform == self.uniform_spec()
    {
        proof { self.uniform_agrees(); }
        self.word.is_uniform()
    }

    pub fn limbs(&self) -> (limbs: &[u64])
        requires self.well_formed()
        ensures
            limbs@ == self.limbs_spec(),
            forall |k: nat| k < self.width_spec() as nat ==>
                BitShiftRegister::input_bit(limbs@, k) == #[trigger] self.bit_spec(k),
            limbs@.len() == BitShiftRegister::limb_count(self.width_spec()),
            self.width_spec() % 64 != 0 ==>
                limbs@[limbs@.len() - 1] >> ((self.width_spec() % 64) as u64) == 0,
    {
        self.word.limbs()
    }

    pub fn wait(&self) -> (wait: u32)
        ensures wait == self.wait_spec()
    {
        self.wait
    }

    pub fn width(&self) -> (width: u32)
        ensures width == self.width_spec()
    {
        self.word.width()
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::FoldedRegister;

    #[test]
    fn import_masks_and_canonicalizes_only_uniform_words() {
        let zero = FoldedRegister::new(&[], 65, 7, 6);
        assert_eq!(zero.limbs(), &[0, 0]);
        assert_eq!(zero.wait(), 0);
        let one = FoldedRegister::new(&[u64::MAX, u64::MAX, 42], 65, 7, 6);
        assert_eq!(one.limbs(), &[u64::MAX, 1]);
        assert_eq!(one.wait(), 0);
        let mixed = FoldedRegister::new(&[u64::MAX], 65, 7, 6);
        assert_eq!(mixed.limbs(), &[u64::MAX, 0]);
        assert_eq!(mixed.wait(), 6);
        assert!(!mixed.label(64 * 7));
    }

    #[test]
    fn folded_transitions_match_a_bit_vector_model() {
        for width in [1u32, 2, 63, 64, 65, 129, 4096] {
            for stride in [1u32, 2, 3, 4096] {
                let input = [0xD3A5_7E18_90BC_1234, 0xA1F0_1357_2468_ACE0];
                let mut bits: Vec<bool> = (0..width)
                    .map(|i| {
                        input.get((i / 64) as usize).copied().unwrap_or(0) >> (i % 64) & 1 == 1
                    })
                    .collect();
                let mut wait = if bits.iter().all(|&bit| bit == bits[0]) {
                    0
                } else {
                    stride - 1
                };
                let mut reg = FoldedRegister::new(&input, width, stride, stride - 1);
                let mut random = 0x9168_2b7d_7513_4be5u64;
                for step in 0..(width.min(130) * 3 + 5) {
                    assert_eq!(
                        reg.wait(),
                        wait,
                        "width={width} stride={stride} step={step}"
                    );
                    for age in [0, (width - 1) * stride / 2, (width - 1) * stride] {
                        assert_eq!(
                            reg.label(age),
                            bits[((age + wait) / stride) as usize],
                            "width={width} stride={stride} step={step} age={age}"
                        );
                    }
                    random ^= random << 13;
                    random ^= random >> 7;
                    random ^= random << 17;
                    let bit = random & 1 == 1;
                    if wait == 0 {
                        bits.rotate_right(1);
                        bits[0] = bit;
                        wait = if bits.iter().all(|&value| value == bits[0]) {
                            0
                        } else {
                            stride - 1
                        };
                    } else {
                        wait -= 1;
                    }
                    reg.push(bit);
                    for (idx, &expected) in bits.iter().enumerate() {
                        assert_eq!(
                            reg.bit_at(idx as u32),
                            expected,
                            "width={width} stride={stride} step={step} bit={idx}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn reaching_a_constant_samples_the_next_event_immediately() {
        let mut reg = FoldedRegister::new(&[1], 2, 3, 0);
        reg.push(true);
        assert_eq!(reg.limbs(), &[3]);
        assert_eq!(reg.wait(), 0);
        reg.push(false);
        assert_eq!(reg.limbs(), &[2]);
        assert_eq!(reg.wait(), 2);
        reg.push(true);
        assert_eq!(reg.limbs(), &[2]);
        assert_eq!(reg.wait(), 1);
        reg.push(true);
        assert_eq!(reg.limbs(), &[2]);
        assert_eq!(reg.wait(), 0);
        reg.push(false);
        assert_eq!(reg.limbs(), &[0]);
        assert_eq!(reg.wait(), 0);
    }

    #[test]
    fn long_constant_batch_keeps_immediate_sampling() {
        let mut reg = FoldedRegister::new(&[], 4096, 4096, 0);
        for _ in 0..10_000 {
            reg.push(false);
        }
        assert!(reg.is_uniform());
        assert_eq!(reg.wait(), 0);
        reg.push(true);
        assert_eq!(reg.wait(), 4095);
        assert!(reg.bit_at(0));
        for _ in 0..4095 {
            reg.push(false);
        }
        assert_eq!(reg.wait(), 0);
        assert!(reg.bit_at(0));
        reg.push(false);
        assert!(!reg.bit_at(0));
        assert!(reg.bit_at(1));
        assert_eq!(reg.wait(), 4095);
    }
}
