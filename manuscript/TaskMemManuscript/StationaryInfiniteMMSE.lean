import TaskMemManuscript.StationaryProductLaw
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Infinite two-sided risk under the finite-dimensional uniform-window law.
The path is indexed relative to target time `time - bits`: age `a` is
coordinate `-a`, and `future f` contains the next `f` coordinates. -/
namespace TaskMemManuscript.StationaryInfiniteMMSE
open MeasureTheory Filter StochasticRecall SamplerConditionalVariance StationarySampling StationaryLaw
open scoped BigOperators Topology
noncomputable section

def innovation (r : ℝ) (x : Path) (a : ℕ) : ℝ :=
  (1-r) * r^a * ((if x (-(a : ℤ)) then 1 else 0) - 1/2)

def stationaryTarget (r : ℝ) (x : Path) : ℝ := 1/2 + ∑' a : ℕ, innovation r x a

def finiteTarget (r : ℝ) (n : ℕ) (x : Path) : ℝ := target r (past n x)

def stationaryProjection (r : ℝ) (bits time : ℕ) (x : Path) : ℝ :=
  1/2 + ∑ a ∈ sampleAges bits time, innovation r x a

theorem innovation_summable (r : ℝ) (x : Path) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (innovation r x) := by
  apply ((summable_geometric_of_lt_one hr0 hr1).mul_left ((1-r)/2)).of_norm_bounded
  intro a
  have hc : 0 ≤ (1-r) * r^a := mul_nonneg (by linarith) (pow_nonneg hr0 _)
  rw [Real.norm_eq_abs, innovation, abs_mul, abs_of_nonneg hc]
  cases x (-(a : ℤ)) <;> simp <;> ring_nf <;> rfl

theorem innovation_norm (r : ℝ) (x : Path) (a : ℕ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖innovation r x a‖ = ((1-r)/2) * r^a := by
  have hc : 0 ≤ (1-r) * r^a := mul_nonneg (by linarith) (pow_nonneg hr0 _)
  rw [Real.norm_eq_abs, innovation, abs_mul, abs_of_nonneg hc]
  cases x (-(a : ℤ)) <;> simp <;> ring

theorem finiteTarget_eq_sum (r : ℝ) (n : ℕ) (x : Path) :
    finiteTarget r n x = 1/2 + ∑ a ∈ Finset.range n, innovation r x a := by
  unfold finiteTarget target
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem finiteTarget_tendsto (r : ℝ) (x : Path) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n => finiteTarget r n x) atTop (𝓝 (stationaryTarget r x)) := by
  simp only [finiteTarget_eq_sum, stationaryTarget]
  exact tendsto_const_nhds.add (innovation_summable r x hr0 hr1).hasSum.tendsto_sum_nat

theorem finiteTarget_norm_le_one (r : ℝ) (n : ℕ) (x : Path)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : ‖finiteTarget r n x‖ ≤ 1 := by
  have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left ((1-r)/2)
  have hs := hg.sum_le_tsum (Finset.range n) (fun a _ =>
    mul_nonneg (by linarith) (pow_nonneg hr0 a))
  have hsum : (∑' a : ℕ, ((1-r)/2) * r^a) = 1/2 := by
    have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((1-r)/2)
    have heq := hgeom.tsum_eq
    have hne : 1-r ≠ 0 := by linarith
    rw [heq]
    field_simp
  rw [hsum] at hs
  calc
    ‖finiteTarget r n x‖ ≤ ‖(1/2 : ℝ)‖ + ‖∑ a ∈ Finset.range n, innovation r x a‖ := by
      rw [finiteTarget_eq_sum]; exact norm_add_le _ _
    _ ≤ 1/2 + ∑ a ∈ Finset.range n, ‖innovation r x a‖ := by
      simpa using add_le_add_left (norm_sum_le (Finset.range n) (innovation r x)) (1/2 : ℝ)
    _ ≤ 1 := by simp_rw [innovation_norm r x _ hr0 hr1]; linarith

theorem finiteTarget_measurable (r : ℝ) (n : ℕ) : Measurable (finiteTarget r n) := by
  have hp : Measurable (past n) := measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  exact (measurable_of_finite (target r : Word n → ℝ)).comp hp

theorem stationaryTarget_measurable (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Measurable (stationaryTarget r) := by
  apply measurable_of_tendsto_metrizable (finiteTarget_measurable r)
  exact tendsto_pi_nhds.mpr (fun x => finiteTarget_tendsto r x hr0 hr1)

theorem stationaryTarget_norm_le_one (r : ℝ) (x : Path) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ‖stationaryTarget r x‖ ≤ 1 := by
  exact le_of_tendsto' (finiteTarget_tendsto r x hr0 hr1).norm
    (fun n => finiteTarget_norm_le_one r n x hr0 hr1)

theorem stationaryRisk_integrable (μ : Measure Path) [IsProbabilityMeasure μ]
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (d : Path → ℝ)
    (hd : Measurable d) (B : ℝ) (hB : ∀ x, ‖d x‖ ≤ B) :
    Integrable (fun x => (stationaryTarget r x - d x)^2) μ := by
  apply Integrable.of_bound (((stationaryTarget_measurable r hr0 hr1).sub hd).pow_const 2).aestronglyMeasurable ((1+B)^2)
  filter_upwards [] with x
  have hnorm : ‖stationaryTarget r x - d x‖ ≤ 1+B :=
    (norm_sub_le _ _).trans (add_le_add (stationaryTarget_norm_le_one r x hr0 hr1) (hB x))
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm _

/-- Dominated convergence for the actual series and any bounded measurable decoder. -/
theorem risk_integral_tendsto (μ : Measure Path) [IsProbabilityMeasure μ]
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (d : Path → ℝ)
    (hd : Measurable d) (B : ℝ) (hB : ∀ x, ‖d x‖ ≤ B) :
    Tendsto (fun n => ∫ x, (finiteTarget r n x - d x)^2 ∂μ) atTop
      (𝓝 (∫ x, (stationaryTarget r x - d x)^2 ∂μ)) := by
  apply tendsto_integral_filter_of_norm_le_const
  · exact Filter.Eventually.of_forall (fun n =>
      ((finiteTarget_measurable r n).sub hd).pow_const 2 |>.aestronglyMeasurable)
  · refine ⟨(1+B)^2, Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (fun x => ?_))⟩
    have hnorm : ‖finiteTarget r n x - d x‖ ≤ 1+B :=
      (norm_sub_le _ _).trans (add_le_add (finiteTarget_norm_le_one r n x hr0 hr1) (hB x))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm _
  · exact Filter.Eventually.of_forall (fun x =>
      ((finiteTarget_tendsto r x hr0 hr1).sub tendsto_const_nhds).pow 2)

theorem finite_integrated_identity (μ : Measure Path) (law : UniformWindows μ)
    (r : ℝ) (bits time n f : ℕ) (d : Word n → Word f → ℝ)
    (hd : ∀ v, Retained (retained bits time n) (fun w => d w v)) :
    (∫ x, (finiteTarget r n x - d (past n x) (future f x))^2 ∂μ) =
      finiteRisk r bits time n +
      (∫ x, (projection r bits time (past n x) - d (past n x) (future f x))^2 ∂μ) := by
  change (∫ x, (target r (past n x) - d (past n x) (future f x))^2 ∂μ) = _
  rw [law n f (fun w v => (target r w - d w v)^2),
      law n f (fun w v => (projection r bits time w - d w v)^2)]
  have h : ∀ v : Word f,
      (∑ w : Word n, (target r w - d w v)^2) =
      (2^n : ℝ) * finiteRisk r bits time n +
      ∑ w : Word n, (projection r bits time w - d w v)^2 := by
    intro v
    have ht := finite_mmse r bits time n (fun w => d w v) (hd v)
    have hp : (2^n : ℝ) ≠ 0 := by positivity
    apply (div_eq_iff hp).mp at ht
    field_simp at ht
    nlinarith
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => arg 2; arg 1; rw [Finset.sum_comm]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_add]
  have hp : (2^n : ℝ) ≠ 0 := by positivity
  have hq : (2^f : ℝ) ≠ 0 := by positivity
  field_simp

/-- A window containing every sampled age represents the full finite projection. -/
theorem projection_eq_stationary (r : ℝ) (bits time n : ℕ) (x : Path)
    (hn : ∀ a ∈ sampleAges bits time, a < n) :
    projection r bits time (past n x) = stationaryProjection r bits time x := by
  unfold projection stationaryProjection
  congr 1
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    simpa [retained] using hi
  · intro i hi j hj hij
    exact Fin.ext hij
  · intro a ha
    exact ⟨⟨a, hn a ha⟩, by simpa [retained] using ha, rfl⟩
  · intro i hi
    rfl

def wordPrefix {N n : ℕ} (h : N ≤ n) (w : Word n) : Word N :=
  fun i => w ⟨i.val, lt_of_lt_of_le i.isLt h⟩

theorem prefix_past {N n : ℕ} (h : N ≤ n) (x : Path) :
    wordPrefix h (past n x) = past N x := by rfl

theorem prefix_retained (bits time N n : ℕ) (h : N ≤ n)
    (d : Word N → ℝ) (hd : Retained (retained bits time N) d) :
    Retained (retained bits time n) (fun w => d (wordPrefix h w)) := by
  intro x y hxy
  apply hd
  intro i hi
  have hi' : (⟨i.val, lt_of_lt_of_le i.isLt h⟩ : Fin n) ∈ retained bits time n := by
    simpa [retained] using hi
  exact hxy _ hi'

theorem exists_sample_window (bits time : ℕ) :
    ∃ N, ∀ a ∈ sampleAges bits time, a < N := by
  refine ⟨(sampleAges bits time).sup id + 1, ?_⟩
  intro a ha
  have h := Finset.le_sup (f := id) ha
  dsimp at h
  omega

/-- Exact global squared-risk decomposition for any finite retained decoder,
including arbitrary nonlinear dependence on an independent finite future word. -/
theorem stationary_mmse (μ : Measure Path) [IsProbabilityMeasure μ]
    (law : UniformWindows μ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (bits time N f : ℕ) (hn : ∀ a ∈ sampleAges bits time, a < N)
    (d : Word N → Word f → ℝ)
    (hd : ∀ v, Retained (retained bits time N) (fun w => d w v)) :
    (∫ x, (stationaryTarget r x - d (past N x) (future f x))^2 ∂μ) =
      ((1-r)/(4*(1+r)) - sampledGain r bits time true) +
      (∫ x, (stationaryProjection r bits time x - d (past N x) (future f x))^2 ∂μ) := by
  let dec : Path → ℝ := fun x => d (past N x) (future f x)
  have hp : Measurable (past N) := measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  have hf : Measurable (future f) := measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  have hm : Measurable dec :=
    (measurable_of_finite (fun p : Word N × Word f => d p.1 p.2)).comp (hp.prodMk hf)
  obtain ⟨B, hB⟩ := Finite.bddAbove_range (fun p : Word N × Word f => ‖d p.1 p.2‖)
  have hb : ∀ x, ‖dec x‖ ≤ B := fun x => hB ⟨⟨past N x, future f x⟩, rfl⟩
  have hlim := risk_integral_tendsto μ r hr0 hr1 dec hm B hb
  have hr := (finiteRisk_tendsto r bits time hr0 hr1).add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
      ∫ x, (stationaryProjection r bits time x - dec x)^2 ∂μ) atTop _)
  have hevent : (fun n => ∫ x, (finiteTarget r n x - dec x)^2 ∂μ) =ᶠ[atTop]
      (fun n => finiteRisk r bits time n +
        ∫ x, (stationaryProjection r bits time x - dec x)^2 ∂μ) := by
    filter_upwards [eventually_ge_atTop N] with n hN
    have hh := finite_integrated_identity μ law r bits time n f
      (fun w v => d (wordPrefix hN w) v)
      (fun v => prefix_retained bits time N n hN (fun w => d w v) (hd v))
    have hages : ∀ a ∈ sampleAges bits time, a < n := fun a ha => lt_of_lt_of_le (hn a ha) hN
    simpa only [prefix_past, projection_eq_stationary r bits time n _ hages, dec] using hh
  exact tendsto_nhds_unique hlim (hr.congr' hevent.symm)

/-- The finite retained projection attains the minimum among these decoders. -/
theorem stationary_optimal (μ : Measure Path) [IsProbabilityMeasure μ]
    (law : UniformWindows μ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (bits time N f : ℕ) (hn : ∀ a ∈ sampleAges bits time, a < N) :
    (∫ x, (stationaryTarget r x - stationaryProjection r bits time x)^2 ∂μ) =
      ((1-r)/(4*(1+r)) - sampledGain r bits time true) ∧
    ∀ (d : Word N → Word f → ℝ),
      (∀ v, Retained (retained bits time N) (fun w => d w v)) →
      (∫ x, (stationaryTarget r x - stationaryProjection r bits time x)^2 ∂μ) ≤
      (∫ x, (stationaryTarget r x - d (past N x) (future f x))^2 ∂μ) := by
  have hp : ∀ x, projection r bits time (past N x) = stationaryProjection r bits time x :=
    fun x => projection_eq_stationary r bits time N x hn
  have hatt := stationary_mmse μ law r hr0 hr1 bits time N f
    hn (fun w _ => projection r bits time w) (fun _ => projection_retained r bits time N)
  simp only [hp, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, add_zero] at hatt
  refine ⟨hatt, ?_⟩
  intro d hd
  rw [hatt, stationary_mmse μ law r hr0 hr1 bits time N f hn d hd]
  exact le_add_of_nonneg_right (integral_nonneg (fun x => sq_nonneg _))

theorem stationary_suffix (μ : Measure Path) [IsProbabilityMeasure μ]
    (law : UniformWindows μ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : ℕ) (d : Word f → ℝ) :
    (∫ x, (stationaryTarget r x - d (future f x))^2 ∂μ) =
      (1-r)/(4*(1+r)) + (∫ x, (1/2 - d (future f x))^2 ∂μ) := by
  have hn : ∀ a ∈ sampleAges 0 0, a < 0 := by simp [sampleAges]
  have h := stationary_mmse μ law r hr0 hr1 0 0 0 f hn (fun _ v => d v)
    (fun _ => by intro x y hxy; rfl)
  simpa [stationaryProjection, sampleAges, sampledGain] using h

theorem stationary_suffix_optimal (μ : Measure Path) [IsProbabilityMeasure μ]
    (law : UniformWindows μ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (f : ℕ) :
    (∫ x, (stationaryTarget r x - 1/2)^2 ∂μ) = (1-r)/(4*(1+r)) ∧
    ∀ d : Word f → ℝ,
      (∫ x, (stationaryTarget r x - 1/2)^2 ∂μ) ≤
      (∫ x, (stationaryTarget r x - d (future f x))^2 ∂μ) := by
  have hatt := stationary_suffix μ law r hr0 hr1 f (fun _ => 1/2)
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    integral_zero, add_zero] at hatt
  refine ⟨hatt, ?_⟩
  intro d
  rw [hatt, stationary_suffix μ law r hr0 hr1 f d]
  exact le_add_of_nonneg_right (integral_nonneg (fun x => sq_nonneg _))

/-- On the two-sided iid fair source, the optimal suffix risk and the attained
sampler risk differ by the stated parity-dependent amount. All finite future
observations are independent of the target. -/
theorem stationary_separation (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (bits time : ℕ) (hb : 4 ≤ bits) (ht : bits ≤ time) :
    let μ := StationaryProductLaw.μ
    let suffix := ∫ x, (stationaryTarget r x - 1/2)^2 ∂μ
    let sampler := ∫ x, (stationaryTarget r x - stationaryProjection r bits time x)^2 ∂μ
    suffix = (1-r)/(4*(1+r)) ∧
      (∀ d : Word bits → ℝ, suffix ≤ ∫ x, (stationaryTarget r x - d (future bits x))^2 ∂μ) ∧
      suffix - sampler = sampledGain r bits time true ∧
      (1-r)^2*r^2/4 ≤ suffix - sampler ∧
      ((time-bits)%2 = 0 → (1-r)^2/4 ≤ suffix - sampler) := by
  dsimp only
  have law := StationaryProductLaw.stationary_uniform
  obtain ⟨N, hn⟩ := exists_sample_window bits time
  obtain ⟨hs, hopt⟩ := stationary_suffix_optimal _ law r hr0.le hr1 bits
  have ha := (stationary_optimal _ law r hr0.le hr1 bits time N bits hn).1
  refine ⟨hs, hopt, ?_⟩
  rw [hs, ha, sub_sub_cancel]
  exact ⟨rfl, limiting_gain_bounds r bits time hr0.le hr1.le hb ht⟩

#print axioms stationary_separation
#print axioms stationaryRisk_integrable
#print axioms stationary_suffix_optimal
#print axioms stationary_optimal
#print axioms stationary_suffix
#print axioms stationary_mmse
#print axioms projection_eq_stationary
#print axioms prefix_retained
#print axioms risk_integral_tendsto
#print axioms finite_integrated_identity
#print axioms innovation_summable
#print axioms finiteTarget_tendsto
end
end TaskMemManuscript.StationaryInfiniteMMSE
