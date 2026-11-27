import TaskMemManuscript.SamplerConditionalVariance

/-! Finite-window projections of the stationary, two-sided sampler.
Age `a` denotes the innovation at integer time `time - bits - a`.
The word is ordered by age, so coordinates can represent samples before zero.
The results concern finite fair-bit products and limits of their conditional
risks. They do not construct an infinite probability space or identify a
measure-theoretic conditional expectation on it. -/
namespace TaskMemManuscript.StationarySampling

open scoped BigOperators Topology
open Filter StochasticRecall SamplerConditionalVariance
noncomputable section

/-- The actual retained sample ages, including samples at negative times. -/
def sampleAges (bits time : ℕ) : Finset ℕ :=
  ((Finset.range (bits - 1)).filter (fun k => sampleIndex time k ≤ (time : ℤ) - bits)).image
    (fun k => (((time : ℤ) - bits) - sampleIndex time k).toNat)

/-- Retained ages within the first `n` innovations preceding the target. -/
def retained (bits time n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => i.val ∈ sampleAges bits time)

def coefficient (r : ℝ) {n : ℕ} (i : Fin n) : ℝ := (1-r) * r^i.val

def target (r : ℝ) {n : ℕ} (x : Word n) : ℝ :=
  1/2 + ∑ i : Fin n, coefficient r i * centered x i

def projection (r : ℝ) (bits time : ℕ) {n : ℕ} (x : Word n) : ℝ :=
  1/2 + ∑ i ∈ retained bits time n, coefficient r i * centered x i

def finiteRisk (r : ℝ) (bits time n : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ \ retained bits time n, (coefficient r i)^2 / 4

/-- On every finite fair-bit window the projection is the exact MMSE, even
against nonlinear decoders of all retained coordinates. -/
theorem finite_mmse (r : ℝ) (bits time n : ℕ)
    (decoder : Word n → ℝ) (hd : Retained (retained bits time n) decoder) :
    (∑ x : Word n, (target r x - decoder x)^2) / (2^n : ℝ) =
      finiteRisk r bits time n +
        (∑ x : Word n, (projection r bits time x - decoder x)^2) / (2^n : ℝ) := by
  have h := finite_projection (retained bits time n) (coefficient r) (1/2) decoder hd
  dsimp only at h
  have heq : ∀ x : Word n, target r x = projection r bits time x +
      ∑ i ∈ Finset.univ \ retained bits time n, coefficient r i * centered x i := by
    intro x
    have hs := Finset.sum_sdiff (Finset.subset_univ (retained bits time n))
      (f := fun i => coefficient r i * centered x i)
    dsimp [target, projection]
    rw [← hs]
    ring
  change (∑ x : Word n, (projection r bits time x +
      ∑ i ∈ Finset.univ \ retained bits time n, coefficient r i * centered x i - decoder x)^2) =
    (∑ i ∈ Finset.univ \ retained bits time n, (coefficient r i)^2) * ((2^n : ℝ)/4) +
      ∑ x : Word n, (projection r bits time x - decoder x)^2 at h
  simp_rw [← heq] at h
  have hp : (2^n : ℝ) ≠ 0 := by positivity
  unfold finiteRisk
  have hs : (∑ i ∈ Finset.univ \ retained bits time n, (coefficient r i)^2 / 4) =
      (∑ i ∈ Finset.univ \ retained bits time n, (coefficient r i)^2) / 4 := by
    rw [Finset.sum_div]
  rw [hs, h]
  field_simp

theorem projection_retained (r : ℝ) (bits time n : ℕ) :
    Retained (retained bits time n) (projection r bits time) := by
  intro x y hxy
  unfold projection
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [centered, hxy i hi]

/-- Pythagorean identity in every retained-information cell. -/
theorem finite_cell_identity (r : ℝ) (bits time n : ℕ) (reference : Word n)
    (decoder : Word n → ℝ) (hd : Retained (retained bits time n) decoder) :
    let s := retained bits time n
    (∑ x : Word n, cellWeight s reference x * (target r x - decoder x)^2) /
        (∑ x : Word n, cellWeight s reference x) =
      finiteRisk r bits time n +
        (∑ x : Word n, cellWeight s reference x * (projection r bits time x - decoder x)^2) /
          (∑ x : Word n, cellWeight s reference x) := by
  dsimp only
  let s := retained bits time n
  let w := cellWeight s reference
  let d : Word n → ℝ := fun x => w x * (projection r bits time x - decoder x)
  have hw : Retained s w := cellWeight_retained s reference
  have hd' : Retained s d := by
    intro x y hxy
    dsimp [d]
    rw [hw x y hxy, projection_retained r bits time n x y hxy, hd x y hxy]
  have hz := residual_orthogonal s (coefficient r) d hd'
  have hs := residual_second_weighted s (coefficient r) w hw
  have heq : ∀ x : Word n, target r x = projection r bits time x +
      ∑ i ∈ Finset.univ \ s, coefficient r i * centered x i := by
    intro x
    have hh := Finset.sum_sdiff (Finset.subset_univ s)
      (f := fun i => coefficient r i * centered x i)
    dsimp [target, projection, s]
    rw [← hh]
    ring
  have hweighted : (∑ x : Word n, w x * (target r x - decoder x)^2) =
      finiteRisk r bits time n * (∑ x : Word n, w x) +
        ∑ x : Word n, w x * (projection r bits time x - decoder x)^2 := by
    calc
      _ = (∑ x : Word n, w x * (∑ i ∈ Finset.univ \ s, coefficient r i * centered x i)^2) +
          2 * (∑ x : Word n, (∑ i ∈ Finset.univ \ s, coefficient r i * centered x i) * d x) +
          ∑ x : Word n, w x * (projection r bits time x - decoder x)^2 := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro x _
            rw [heq x]
            dsimp [d]
            ring
      _ = _ := by rw [hz, hs]; simp [finiteRisk, s]
  change (∑ x : Word n, w x * (target r x - decoder x)^2) / (∑ x : Word n, w x) =
    finiteRisk r bits time n + (∑ x : Word n, w x * (projection r bits time x - decoder x)^2) /
      (∑ x : Word n, w x)
  rw [hweighted]
  have hwpos : (∑ x : Word n, w x) ≠ 0 := (cellWeight_sum_pos s reference).ne'
  field_simp

/-- Each cell has the same exact projected risk, and no decoder using the
retained bits has smaller conditional MSE in that cell. -/
theorem finite_cell_mmse (r : ℝ) (bits time n : ℕ) (reference : Word n)
    (decoder : Word n → ℝ) (hd : Retained (retained bits time n) decoder) :
    let s := retained bits time n
    ((∑ x : Word n, cellWeight s reference x * (target r x - projection r bits time x)^2) /
      (∑ x : Word n, cellWeight s reference x) = finiteRisk r bits time n) ∧
    ((∑ x : Word n, cellWeight s reference x * (target r x - projection r bits time x)^2) /
      (∑ x : Word n, cellWeight s reference x) ≤
     (∑ x : Word n, cellWeight s reference x * (target r x - decoder x)^2) /
      (∑ x : Word n, cellWeight s reference x)) := by
  dsimp only
  have hp := finite_cell_identity r bits time n reference (projection r bits time)
    (projection_retained r bits time n)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, Finset.sum_const_zero, zero_div, add_zero] at hp
  refine ⟨hp, ?_⟩
  rw [hp, finite_cell_identity r bits time n reference decoder hd]
  apply le_add_of_nonneg_right
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (cellWeight_nonneg _ _ x) (sq_nonneg _)
  · exact le_of_lt (cellWeight_sum_pos _ _)

/-- Extra independent future bits may be included in the sampler memory.
For every fixed future word, any decoder using it and the retained past bits
has the same per-cell lower bound and the same optimal past projection. -/
theorem finite_cell_mmse_with_future (r : ℝ) (bits time n futureBits : ℕ)
    (reference : Word n) (future : Word futureBits)
    (decoder : Word futureBits → Word n → ℝ)
    (hd : ∀ f, Retained (retained bits time n) (decoder f)) :
    let s := retained bits time n
    ((∑ x : Word n, cellWeight s reference x * (target r x - projection r bits time x)^2) /
      (∑ x : Word n, cellWeight s reference x) = finiteRisk r bits time n) ∧
    ((∑ x : Word n, cellWeight s reference x * (target r x - projection r bits time x)^2) /
      (∑ x : Word n, cellWeight s reference x) ≤
     (∑ x : Word n, cellWeight s reference x * (target r x - decoder future x)^2) /
      (∑ x : Word n, cellWeight s reference x)) :=
  finite_cell_mmse r bits time n reference (decoder future) (hd future)

/-- The ages are exactly the public sampler's sample indices. -/
theorem sampleAges_gain (r : ℝ) (bits time : ℕ) :
    (∑ a ∈ sampleAges bits time, innovationVariance r a) =
      sampledGain r bits time true := by
  have hinj : Set.InjOn (fun k : ℕ => (((time : ℤ) - bits) - sampleIndex time k).toNat)
      ↑((Finset.range (bits - 1)).filter (fun k => sampleIndex time k ≤ (time : ℤ) - bits)) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have h := congrArg (fun x : ℕ => (x : ℤ)) hab
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr ha'), Int.toNat_of_nonneg (sub_nonneg.mpr hb')] at h
    dsimp [sampleIndex] at h
    omega
  unfold sampleAges
  rw [Finset.sum_image hinj, Finset.sum_filter]
  unfold sampledGain
  apply Finset.sum_congr rfl
  intro k hk
  simp

/-- Once a finite window contains every relevant sample, its exact risk is
finite total innovation variance minus the full stationary sampled gain. -/
theorem finiteRisk_eq (r : ℝ) (bits time n : ℕ)
    (hn : ∀ a ∈ sampleAges bits time, a < n) :
    finiteRisk r bits time n =
      (∑ a ∈ Finset.range n, innovationVariance r a) - sampledGain r bits time true := by
  have hret : (∑ i ∈ retained bits time n, (coefficient r i)^2 / 4) =
      ∑ a ∈ sampleAges bits time, innovationVariance r a := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simpa [retained] using hi
    · intro i hi j hj hij
      exact Fin.ext hij
    · intro a ha
      exact ⟨⟨a, hn a ha⟩, by simpa [retained] using ha, rfl⟩
    · intro i hi
      have hp : (r ^ i.val)^2 = (r^2)^i.val := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      simp [coefficient, innovationVariance, pow_mul, mul_pow, hp]
  have htotal : (∑ i : Fin n, (coefficient r i)^2 / 4) =
      ∑ a ∈ Finset.range n, innovationVariance r a := by
    calc
      _ = ∑ i : Fin n, innovationVariance r i.val := by
        apply Finset.sum_congr rfl
        intro i hi
        have hp : (r ^ i.val)^2 = (r^2)^i.val := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        simp [coefficient, innovationVariance, pow_mul, mul_pow, hp]
      _ = _ := Fin.sum_univ_eq_sum_range _ _
  have hsplit := Finset.sum_sdiff (Finset.subset_univ (retained bits time n))
    (f := fun i => (coefficient r i)^2 / 4)
  rw [hret, sampleAges_gain, htotal] at hsplit
  dsimp [finiteRisk]
  linarith

/-- The retained target-relevant samples form a finite stride-two age set.
The phase is that of `time - bits`; all ages are counted, including those
whose sample time is nonpositive. -/
theorem sampleAges_phase (bits time : ℕ) (ht : bits ≤ time) :
    sampleAges bits time =
      (Finset.range (bits - 1 - (time / 2 - (time - bits) / 2))).image
        (fun j => (time - bits) % 2 + 2*j) := by
  ext a
  simp only [sampleAges, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨k, ⟨hk, hle⟩, hage⟩
    have hnonneg : 0 ≤ ((time : ℤ) - bits) - sampleIndex time k := sub_nonneg.mpr hle
    have heq := congrArg (fun v : ℕ => (v : ℤ)) hage
    rw [Int.toNat_of_nonneg hnonneg] at heq
    dsimp [sampleIndex] at hle heq
    refine ⟨k - (time / 2 - (time - bits) / 2), ?_, ?_⟩ <;> omega
  · rintro ⟨j, hj, hage⟩
    let k := (time / 2 - (time - bits) / 2) + j
    have hk : k < bits - 1 := by dsimp [k]; omega
    have hle : sampleIndex time k ≤ (time : ℤ) - bits := by dsimp [sampleIndex, k]; omega
    refine ⟨k, ⟨hk, hle⟩, ?_⟩
    have hnonneg : 0 ≤ ((time : ℤ) - bits) - sampleIndex time k := sub_nonneg.mpr hle
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hnonneg]
    dsimp [sampleIndex, k] at *
    omega

/-- Exact sampled gain as a parity-dependent finite geometric sum. -/
theorem sampledGain_phase_sum (r : ℝ) (bits time : ℕ) (ht : bits ≤ time) :
    sampledGain r bits time true =
      ((1-r)^2 * r^(2*((time-bits)%2)) / 4) *
        ∑ j ∈ Finset.range (bits - 1 - (time / 2 - (time - bits) / 2)), (r^4)^j := by
  rw [← sampleAges_gain, sampleAges_phase bits time ht]
  rw [Finset.sum_image (by
    intro a ha b hb hab
    dsimp at hab
    omega : Set.InjOn (fun j : ℕ => (time - bits) % 2 + 2*j)
      ↑(Finset.range (bits - 1 - (time / 2 - (time - bits) / 2))))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold innovationVariance
  have hexp : 2 * ((time - bits) % 2 + 2 * j) = 2 * ((time - bits) % 2) + 4*j := by omega
  rw [hexp, pow_add, pow_mul]
  ring

/-- The same gain in closed geometric form, for the public parameter range. -/
theorem sampledGain_phase_closed (r : ℝ) (bits time : ℕ)
    (ht : bits ≤ time) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    sampledGain r bits time true =
      ((1-r)^2 * r^(2*((time-bits)%2)) / 4) *
        (((r^4)^(bits - 1 - (time / 2 - (time - bits) / 2)) - 1) / (r^4 - 1)) := by
  rw [sampledGain_phase_sum r bits time ht, geom_sum_eq]
  have hsq : r^2 < 1 := by nlinarith
  have hfour : r^4 < 1 := by nlinarith [sq_nonneg (r^2), sq_nonneg (1-r^2)]
  linarith

/-- A sample strictly before zero is included at a valid public parameter
choice: bits = time = 8, sample index -2 has target age 2. -/
theorem negative_time_sample_example :
    sampleIndex 8 5 = -2 ∧ 2 ∈ sampleAges 8 8 := by
  norm_num [sampleIndex, sampleAges, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range]
  exact ⟨5, by norm_num [sampleIndex]⟩

/-- Finite iid fair-bit conditional risks converge to the stationary
geometric variance minus the gain from all actual retained sample indices. -/
theorem finiteRisk_tendsto (r : ℝ) (bits time : ℕ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n => finiteRisk r bits time n) atTop
      (𝓝 ((1-r)/(4*(1+r)) - sampledGain r bits time true)) := by
  have hp : 0 ≤ r^2 := sq_nonneg r
  have hp1 : r^2 < 1 := by nlinarith
  have hgeom := (hasSum_geometric_of_lt_one hp hp1).mul_left ((1-r)^2/4)
  have hsum : HasSum (fun a : ℕ => innovationVariance r a) ((1-r)/(4*(1+r))) := by
    convert hgeom using 1
    · funext a
      simp [innovationVariance, pow_mul]
      ring
    · have hne1 : 1-r ≠ 0 := by linarith
      have hne2 : 1+r ≠ 0 := by linarith
      have hne3 : 1-r^2 ≠ 0 := by nlinarith
      field_simp
      ring
  have hevent : (fun n => finiteRisk r bits time n) =ᶠ[atTop]
      (fun n => (∑ a ∈ Finset.range n, innovationVariance r a) - sampledGain r bits time true) := by
    apply eventually_atTop.2
    refine ⟨(sampleAges bits time).sup id + 1, ?_⟩
    intro n hn
    apply finiteRisk_eq
    intro a ha
    have hle := Finset.le_sup (f := id) ha
    dsimp at hle
    omega
  exact ((hsum.tendsto_sum_nat).sub tendsto_const_nhds).congr' hevent.symm

/-- The suffix contains only innovations after the target. Fixing any
independent future word therefore leaves the past word uniformly fair. This
identity is valid for every decoder of that future word. -/
theorem finite_suffix_given_future (r : ℝ) (n futureBits : ℕ)
    (future : Word futureBits) (decoder : Word futureBits → ℝ) :
    (∑ x : Word n, (target r x - decoder future)^2) / (2^n : ℝ) =
      (∑ a ∈ Finset.range n, innovationVariance r a) + (1/2 - decoder future)^2 := by
  have h := finite_mmse r 0 0 n (fun _ => decoder future) (by
    intro x y hxy
    rfl)
  have hzero : sampleAges 0 0 = ∅ := by simp [sampleAges]
  have hret : retained 0 0 n = ∅ := by simp [retained, hzero]
  have hrisk := finiteRisk_eq r 0 0 n (by simp [hzero])
  have hgain : sampledGain r 0 0 true = 0 := by simp [sampledGain]
  rw [hgain, sub_zero] at hrisk
  rw [hrisk] at h
  simp only [hret, projection, Finset.sum_empty, add_zero] at h
  simpa using h

/-- The suffix finite-window MMSE converges to its stationary variance. -/
theorem finite_suffix_tendsto (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n => ∑ a ∈ Finset.range n, innovationVariance r a) atTop
      (𝓝 ((1-r)/(4*(1+r)))) := by
  have h := finiteRisk_tendsto r 0 0 hr0 hr1
  have hzero : sampleAges 0 0 = ∅ := by simp [sampleAges]
  have hgain : sampledGain r 0 0 true = 0 := by simp [sampledGain]
  have heq : (fun n => finiteRisk r 0 0 n) =
      (fun n => ∑ a ∈ Finset.range n, innovationVariance r a) := by
    funext n
    rw [finiteRisk_eq r 0 0 n (by simp [hzero]), hgain, sub_zero]
  simpa [heq, hgain] using h

/-- On a single finite fair-bit product, the mean-square error between
truncations at ages n and m is exactly the variance of their intervening
innovations. -/
theorem finite_tail_second (r : ℝ) (n m : ℕ) (hnm : n ≤ m) :
    let tail := Finset.univ.filter (fun i : Fin m => n ≤ i.val)
    (∑ x : Word m, (∑ i ∈ tail, coefficient r i * centered x i)^2) / (2^m : ℝ) =
      (∑ a ∈ Finset.range m, innovationVariance r a) -
        (∑ a ∈ Finset.range n, innovationVariance r a) := by
  dsimp only
  let tail : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => n ≤ i.val)
  have hs := residual_second tail (coefficient r)
  change (∑ x : Word m, (∑ i ∈ tail, coefficient r i * centered x i)^2) / (2^m : ℝ) = _
  rw [hs]
  have hp : (2^m : ℝ) ≠ 0 := by positivity
  have hdivide : (∑ i ∈ tail, (coefficient r i)^2) * ((2^m : ℝ)/4) / (2^m : ℝ) =
      ∑ i ∈ tail, (coefficient r i)^2 / 4 := by
    rw [← Finset.sum_div]
    field_simp
  rw [hdivide]
  have hsum : (∑ i ∈ tail, (coefficient r i)^2 / 4) =
      ∑ a ∈ Finset.Ico n m, innovationVariance r a := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi, i.isLt]
    · intro i hi j hj hij
      exact Fin.ext hij
    · intro a ha
      have ha' := Finset.mem_Ico.mp ha
      exact ⟨⟨a, ha'.2⟩, by simp [tail, ha'.1], rfl⟩
    · intro i hi
      have hp' : (r ^ i.val)^2 = (r^2)^i.val := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      simp [coefficient, innovationVariance, pow_mul, mul_pow, hp']
  rw [hsum, Finset.sum_Ico_eq_sub _ hnm]

/-- Every finite truncation tail is bounded by the remaining stationary
innovation variance. The bound is independent of the later depth `m`. -/
theorem finite_tail_bound (r : ℝ) (n m : ℕ) (hnm : n ≤ m)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let tail := Finset.univ.filter (fun i : Fin m => n ≤ i.val)
    (∑ x : Word m, (∑ i ∈ tail, coefficient r i * centered x i)^2) / (2^m : ℝ) ≤
      (1-r)/(4*(1+r)) - (∑ a ∈ Finset.range n, innovationVariance r a) := by
  dsimp only
  rw [finite_tail_second r n m hnm]
  have hbound : (∑ a ∈ Finset.range m, innovationVariance r a) ≤ (1-r)/(4*(1+r)) := by
    apply ge_of_tendsto (finite_suffix_tendsto r hr0 hr1)
    filter_upwards [eventually_ge_atTop m] with p hp
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hp)
    intro a ha hnot
    exact innovation_nonneg r a
  linarith

/-- The uniform bound for the finite mean-square tails vanishes. -/
theorem finite_tail_bound_tendsto (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n => (1-r)/(4*(1+r)) -
      (∑ a ∈ Finset.range n, innovationVariance r a)) atTop (𝓝 0) := by
  have hc : Tendsto (fun _ : ℕ => (1-r)/(4*(1+r))) atTop (𝓝 ((1-r)/(4*(1+r)))) :=
    tendsto_const_nhds
  simpa using hc.sub (finite_suffix_tendsto r hr0 hr1)

/-- Difference of exact finite suffix and sampler MMSEs converges to the
sampled gain, with no assumption that all samples occur after time zero. -/
theorem finiteRisk_difference_tendsto (r : ℝ) (bits time : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n => (∑ a ∈ Finset.range n, innovationVariance r a) -
      finiteRisk r bits time n) atTop (𝓝 (sampledGain r bits time true)) := by
  have h := (finite_suffix_tendsto r hr0 hr1).sub (finiteRisk_tendsto r bits time hr0 hr1)
  have hid : (1-r)/(4*(1+r)) -
      ((1-r)/(4*(1+r)) - sampledGain r bits time true) = sampledGain r bits time true := by ring
  simpa only [hid] using h

/-- The limiting finite-MMSE improvement satisfies both manuscript bounds. -/
theorem limiting_gain_bounds (r : ℝ) (bits time : ℕ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hbits : 4 ≤ bits) (ht : bits ≤ time) :
    (1-r)^2*r^2/4 ≤ sampledGain r bits time true ∧
      ((time-bits)%2 = 0 → (1-r)^2/4 ≤ sampledGain r bits time true) := by
  exact ⟨sampledGain_uniform_bound r bits time hr0 hr1 hbits ht,
    fun heven => sampledGain_even_bound r bits time hbits ht heven⟩

/-- For any chosen retained-bit cell at each depth, its exact finite
conditional MMSE converges to the public stationary sampler expression. -/
theorem finite_cell_mmse_tendsto (r : ℝ) (bits time : ℕ)
    (reference : (n : ℕ) → Word n) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n =>
      (∑ x : Word n, cellWeight (retained bits time n) (reference n) x *
        (target r x - projection r bits time x)^2) /
      (∑ x : Word n, cellWeight (retained bits time n) (reference n) x)) atTop
      (𝓝 ((1-r)/(4*(1+r)) - sampledGain r bits time true)) := by
  have heq : (fun n =>
      (∑ x : Word n, cellWeight (retained bits time n) (reference n) x *
        (target r x - projection r bits time x)^2) /
      (∑ x : Word n, cellWeight (retained bits time n) (reference n) x)) =
        (fun n => finiteRisk r bits time n) := by
    funext n
    exact (finite_cell_mmse r bits time n (reference n) (projection r bits time)
      (projection_retained r bits time n)).1
  rw [heq]
  exact finiteRisk_tendsto r bits time hr0 hr1

#print axioms finite_tail_bound
#print axioms finite_tail_bound_tendsto
#print axioms finite_tail_second
#print axioms finite_cell_mmse_with_future
#print axioms finite_suffix_given_future
#print axioms finite_suffix_tendsto
#print axioms finiteRisk_difference_tendsto
#print axioms limiting_gain_bounds
#print axioms sampledGain_phase_sum
#print axioms sampledGain_phase_closed
#print axioms negative_time_sample_example
#print axioms sampleAges_phase
#print axioms finite_cell_identity
#print axioms finite_cell_mmse
#print axioms finite_cell_mmse_tendsto
#print axioms finiteRisk_tendsto
#print axioms finite_mmse
#print axioms sampleAges_gain
#print axioms finiteRisk_eq
end
end TaskMemManuscript.StationarySampling
