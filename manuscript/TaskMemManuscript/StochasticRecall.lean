import CausalMemory.Binary
import CausalMemory.IndexedRecall
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Finite independent-source experiments, uniform-age risk, and sampler gain. -/
namespace TaskMemManuscript.StochasticRecall

open scoped BigOperators

abbrev Word (t : ℕ) := Fin t → Bool

/-- State after `u` inputs, with zero initial state. -/
def zeroState (r : ℚ) {t : ℕ} (x : Word t) (u : ℕ) : ℚ :=
  ∑ i : Fin t, if i.val < u then (1-r) * r ^ (u-1-i.val) * (if x i then 1 else 0) else 0

/-- Independent seed weights; source words and query ages are uniform by
construction.  The encoder may depend on the entire source and on its seed. -/
structure Experiment (t n : ℕ) (R M : Type*) [Fintype R] where
  seedWeight : R → ℚ
  seed_nonneg : ∀ r, 0 ≤ seedWeight r
  seed_total : ∑ r, seedWeight r = 1
  encode : Word t → R → M
  read : M → Fin n → ℚ

/-- Exact MSE, averaging separately over source, seed, and independent age. -/
def meanRisk {t n : ℕ} {R M : Type*} [Fintype R] (r : ℚ)
    (e : Experiment t n R M) : ℚ :=
  (∑ j : Fin n, ∑ x : Word t, ∑ seed : R,
    e.seedWeight seed * (zeroState r x (t-j.val) - e.read (e.encode x seed) j)^2)
      / (2^t : ℚ) / n

/-- The independent-uniform age law is the arithmetic mean of fixed-age risks. -/
def ageRisk {t n : ℕ} {R M : Type*} [Fintype R] (r : ℚ)
    (e : Experiment t n R M) (j : Fin n) : ℚ :=
  (∑ x : Word t, ∑ seed : R,
    e.seedWeight seed * (zeroState r x (t-j.val) - e.read (e.encode x seed) j)^2)
      / (2^t : ℚ)

theorem meanRisk_eq_mean_ageRisk {t n : ℕ} {R M : Type*} [Fintype R]
    (r : ℚ) (e : Experiment t n R M) :
    meanRisk r e = (∑ j : Fin n, ageRisk r e j) / n := by
  simp only [meanRisk, ageRisk, Finset.sum_div]

/-- The same experiment over all real parameters.  Encoder randomness is an
independent finite seed; no seed is passed to the reader unless encoded in M. -/
structure RealExperiment (t n : ℕ) (R M : Type*) [Fintype R] where
  seedWeight : R → ℝ
  seed_nonneg : ∀ r, 0 ≤ seedWeight r
  seed_total : ∑ r, seedWeight r = 1
  encode : Word t → R → M
  read : M → Fin n → ℝ

noncomputable def realState (r : ℝ) {t : ℕ} (x : Word t) (u : ℕ) : ℝ :=
  ∑ i : Fin t, if i.val < u then (1-r) * r ^ (u-1-i.val) * (if x i then 1 else 0) else 0

noncomputable def realMeanRisk {t n : ℕ} {R M : Type*} [Fintype R] (r : ℝ)
    (e : RealExperiment t n R M) : ℝ :=
  (∑ j : Fin n, ∑ x : Word t, ∑ seed : R,
    e.seedWeight seed * (realState r x (t-j.val) - e.read (e.encode x seed) j)^2)
      / (2^t : ℝ) / n

/-- Input index producing the queried state; ages run from zero to n-1. -/
def targetInputIndex {t n : ℕ} (hn : n ≤ t) (j : Fin n) : Fin t :=
  ⟨t-1-j.val, by have := j.isLt; omega⟩

/-- Joint mass of a memory value, a pre-index prefix, and one input bit.
The seed is summed out and is not itself visible to the decoder. -/
noncomputable def cellMass {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) (m : M) (history : Word t)
    (b : Bool) : ℝ := by
  classical
  exact (∑ x : Word t, ∑ seed : R,
    if (∀ k : Fin t, k.val < i.val → x k = history k) ∧
       e.encode x seed = m ∧ x i = b then e.seedWeight seed else 0) / (2^t : ℝ)

noncomputable def conditionalError {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) (m : M) (history : Word t) : ℝ :=
  let a := cellMass e i m history false
  let b := cellMass e i m history true
  let q := b/(a+b)
  min q (1-q)

noncomputable def meanConditionalError {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (hn : n ≤ t) : ℝ :=
  (∑ j : Fin n, ∑ x : Word t, ∑ seed : R,
    e.seedWeight seed * conditionalError e (targetInputIndex hn j) (e.encode x seed) x)
      / (2^t : ℝ) / n

/-- The finite conditional-entropy inequality used in the uniform-age converse. -/
def ConditionalEntropyObligation : Prop :=
  ∀ (t n S : ℕ) (R M : Type) [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (hn : n ≤ t) (p : ℝ),
    0 < n → Fintype.card M ≤ 2^S → 0 ≤ p → p ≤ 1/2 →
    Real.binEntropy p = max 0 (1 - (S : ℝ)/n) * Real.log 2 →
    p ≤ meanConditionalError e hn

/-- The uniform-age risk bound, with `p` specifying the inverse entropy value. -/
def ConverseObligation : Prop :=
  ∀ (t n S : ℕ) (R M : Type) [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (r p : ℝ),
    0 < n → n ≤ t → Fintype.card M ≤ 2^S → 0 < r → r < 1 →
    0 ≤ p → p ≤ 1/2 →
    Real.binEntropy p = max 0 (1 - (S : ℝ)/n) * Real.log 2 →
    (1-r)^2 * p / 2 ≤ realMeanRisk r e

/-- Algebraic part of the conditional-entropy argument. -/
theorem binary_variance_ge_half_error (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    min q (1-q) / 2 ≤ q*(1-q) := by
  by_cases h : q ≤ 1/2
  · rw [min_eq_left (by linarith)]
    nlinarith
  · rw [min_eq_right (by linarith)]
    nlinarith

/-- Two-point conditional MMSE identity, with arbitrary extra observations
encoded by nonnegative masses `p0` and `p1`. -/
theorem two_point_mmse (p0 p1 z0 z1 a : ℝ)
    (ht : 0 < p0+p1) :
    p0*p1/(p0+p1)*(z1-z0)^2 ≤ p0*(z0-a)^2+p1*(z1-a)^2 := by
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ ht).2
  have hs : 0 ≤ ((p0+p1)*a-(p0*z0+p1*z1))^2 := sq_nonneg _
  nlinarith [hs]

/-- A fixed observation contributes this much innovation variance. -/
def innovationVariance {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (age : ℕ) : K := (1-r)^2 * r^(2*age) / 4

def finiteVariance (r : ℚ) (u : ℕ) : ℚ :=
  ∑ a ∈ Finset.range u, innovationVariance r a

def stationaryVariance (r : ℚ) : ℚ := (1-r) / (4*(1+r))

theorem innovation_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (age : ℕ) : 0 ≤ innovationVariance r age := by
  unfold innovationVariance
  have hp : 0 ≤ r^(2*age) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) _
  positivity

/-- Exact sampled innovation gain.  Negative sample times are available only
in the two-sided stationary experiment. -/
def sampleIndex (t k : ℕ) : ℤ := 2 * ((↑(t/2) : ℤ) - k)

def sampledGain {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (S t : ℕ) (stationary : Bool) : K :=
  ∑ k ∈ Finset.range (S-1),
    let i := sampleIndex t k
    if i ≤ (t-S : ℤ) ∧ (stationary = true ∨ 1 ≤ i) then
      innovationVariance r (((t-S : ℤ)-i).toNat)
    else 0

theorem sampledGain_nonneg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (S t : ℕ) (stationary : Bool) :
    0 ≤ sampledGain r S t stationary := by
  unfold sampledGain
  apply Finset.sum_nonneg
  intro k _
  dsimp only
  split
  · exact innovation_nonneg r _
  · norm_num

/-- Startup has no retained innovation at the paper's counterexample. -/
theorem startup_zero_gain : sampledGain (1/2 : ℚ) 4 5 false = 0 := by
  norm_num [sampledGain, sampleIndex, innovationVariance, Finset.sum_range_succ]

/-- Both target phases exhibit stationary gain in a concrete exact model. -/
theorem stationary_phase_examples :
    sampledGain (1/2 : ℚ) 4 5 true = 1/64 ∧
    sampledGain (1/2 : ℚ) 4 6 true = 1/16 := by
  norm_num [sampledGain, sampleIndex, innovationVariance, Finset.sum_range_succ]

/-- In the filled sampler, the newest even index at or before the target is
among the `S-1` retained even indices. -/
theorem target_sample_retained (S t : ℕ) (hS : 4 ≤ S) (ht : S ≤ t) :
    let u := t-S
    let i := u-u%2
    (t/2-i/2) ≤ S-2 ∧ i ≤ u ∧ u-i ≤ 1 := by
  dsimp
  omega

/-- The contribution of that sampled bit is the even-age term or the
one-step attenuated term. -/
theorem target_innovation {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (u : ℕ) :
    innovationVariance r (u-(u-u%2)) =
      if u%2 = 0 then (1-r)^2/4 else (1-r)^2*r^2/4 := by
  have hd : u - (u-u%2) = u%2 := by omega
  rw [hd]
  have hmod : u % 2 = 0 ∨ u % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [innovationVariance, h]

/-- The nearest retained sample supplies at least its own variance term. -/
theorem sampledGain_ge_target {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (S t : ℕ) (hS : 4 ≤ S) (ht : S ≤ t) :
    innovationVariance r ((t-S)%2) ≤ sampledGain r S t true := by
  let u := t-S
  let i := u-u%2
  let k := t/2-i/2
  have hk : k ∈ Finset.range (S-1) := by
    simp only [Finset.mem_range]
    dsimp [k, i, u]
    omega
  have hi : sampleIndex t k = (i : ℤ) := by
    dsimp [sampleIndex, k, i, u]
    omega
  have hle : (i : ℤ) ≤ (t : ℤ)-S := by dsimp [i, u]; omega
  have hage : (((t : ℤ)-S)-(i : ℤ)).toNat = u%2 := by dsimp [i, u]; omega
  have hsum := Finset.single_le_sum
    (f := fun k => let i := sampleIndex t k
      if i ≤ (t-S : ℤ) ∧ (true = true ∨ 1 ≤ i) then
        innovationVariance r (((t-S : ℤ)-i).toNat) else 0)
    (fun k _ => by dsimp only; split <;> simp [innovation_nonneg]) hk
  change (if sampleIndex t k ≤ (t : ℤ)-S ∧ (true = true ∨ 1 ≤ sampleIndex t k) then
    innovationVariance r (((t : ℤ)-S-sampleIndex t k).toNat) else 0) ≤ sampledGain r S t true at hsum
  simpa [hi, hle, hage, u] using hsum

/-- Arithmetic part of the stationary separation, for every real rho (and any ordered field rho)
in the physical interval.  The identification of this sum with conditional
MSE is a separate probability obligation. -/
theorem sampledGain_uniform_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (S t : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hS : 4 ≤ S) (ht : S ≤ t) :
    (1-r)^2*r^2/4 ≤ sampledGain r S t true := by
  have hg := sampledGain_ge_target r S t hS ht
  have hr2 : r^2 ≤ 1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hr2 (sq_nonneg (1-r))
  have hmod : (t-S)%2 = 0 ∨ (t-S)%2 = 1 := by omega
  rcases hmod with h | h <;> simp [innovationVariance, h] at hg <;> nlinarith

theorem sampledGain_even_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (r : K) (S t : ℕ)
    (hS : 4 ≤ S) (ht : S ≤ t) (heven : (t-S)%2 = 0) :
    (1-r)^2/4 ≤ sampledGain r S t true := by
  simpa [innovationVariance, heven] using sampledGain_ge_target r S t hS ht

#print axioms binary_variance_ge_half_error
#print axioms meanRisk_eq_mean_ageRisk
#print axioms two_point_mmse
#print axioms innovation_nonneg
#print axioms sampledGain_nonneg
#print axioms startup_zero_gain
#print axioms stationary_phase_examples
#print axioms target_sample_retained
#print axioms target_innovation
#print axioms sampledGain_ge_target
#print axioms sampledGain_uniform_bound
#print axioms sampledGain_even_bound
end TaskMemManuscript.StochasticRecall
