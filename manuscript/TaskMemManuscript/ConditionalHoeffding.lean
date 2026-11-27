import TaskMemManuscript.AnytimeDemand

/-! Conditional Hoeffding for bounded losses and the fixed-time tail.
The conditional-expectation kernel reduces each step to scalar Hoeffding. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

set_option maxHeartbeats 800000

namespace TaskMemManuscript.ConditionalHoeffding

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

/-- A bounded, conditionally centred variable in a predictable interval of width one. -/
theorem conditional_hoeffding (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (X L : Ω → ℝ)
    (hX : @Measurable Ω ℝ mΩ _ X) (hL : Measurable[m] L)
    (hglobal : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-1 : ℝ) 1)
    (hinterval : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (L ω) (L ω + 1))
    (hcenter : μ[X | m] =ᵐ[μ.trim hm] 0) :
    HasCondSubgaussianMGF m hm X (1 / 4) μ := by
  have hInt : Integrable X μ := Integrable.of_mem_Icc (μ := μ) (-1) 1 hX.aemeasurable hglobal
  have hkernel_bounds : ∀ᵐ ω ∂(μ.trim hm), ∀ᵐ y ∂(condExpKernel (mΩ := mΩ) μ m ω),
      X y ∈ Set.Icc (L y) (L y + 1) := by
    apply Measure.ae_ae_of_ae_comp (mα := m) (mβ := mΩ) (μ := μ.trim hm)
      (κ := condExpKernel (mΩ := mΩ) μ m)
    rwa [condExpKernel_comp_trim (mΩ := mΩ) (μ := μ) hm]
  have hkernel_L : ∀ᵐ ω ∂(μ.trim hm), ∀ᵐ y ∂(condExpKernel (mΩ := mΩ) μ m ω), L y = L ω := by
    apply Measure.ae_ae_of_ae_compProd (mα := m) (mβ := mΩ) (μ := μ.trim hm)
      (κ := condExpKernel (mΩ := mΩ) μ m) (p := fun p => L p.2 = L p.1)
    rw [compProd_trim_condExpKernel (mΩ := mΩ) (μ := μ) hm]
    have hdiag : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
      (measurable_id'' hm).prodMk measurable_id
    apply (@ae_map_iff Ω (Ω × Ω) mΩ (m.prod mΩ) μ Function.diag
      (@Measurable.aemeasurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ hdiag)
      (fun p => L p.2 = L p.1) ?_).2
    · filter_upwards with ω
      rfl
    · exact measurableSet_eq_fun (hL.mono hm le_rfl |>.comp measurable_snd)
        (hL.comp measurable_fst)
  have hkernel_center : ∀ᵐ ω ∂(μ.trim hm),
      ∫ y, X y ∂(condExpKernel (mΩ := mΩ) μ m ω) = 0 := by
    filter_upwards [condExp_ae_eq_trim_integral_condExpKernel (mΩ := mΩ) (μ := μ) hm hInt,
      hcenter] with ω he hc
    simpa using he.symm.trans hc
  refine ⟨?_, ?_⟩
  · intro t
    rw [condExpKernel_comp_trim (mΩ := mΩ) (μ := μ) hm]
    exact integrable_exp_mul_of_mem_Icc hX.aemeasurable hglobal
  · filter_upwards [hkernel_bounds, hkernel_L, hkernel_center] with ω hb hl hc t
    have hbound : ∀ᵐ y ∂(condExpKernel (mΩ := mΩ) μ m ω), X y ∈ Set.Icc (L ω) (L ω + 1) := by
      filter_upwards [hb, hl] with y hy he
      simpa [he] using hy
    have hh := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX.aemeasurable hbound hc
    have hmfg := hh.mgf_le t
    convert hmfg using 1; norm_num

/-- Conditional Hoeffding for the loss minus its conditional mean. -/
theorem bounded_loss_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (loss : Ω → ℝ)
    (hloss : @Measurable Ω ℝ mΩ _ loss)
    (hbound : ∀ᵐ ω ∂μ, loss ω ∈ Set.Icc (0 : ℝ) 1) :
    HasCondSubgaussianMGF m hm (fun ω => loss ω - μ[loss | m] ω) (1 / 4) μ := by
  have hi : Integrable loss μ := Integrable.of_mem_Icc (μ := μ) 0 1 hloss.aemeasurable hbound
  have hmean : StronglyMeasurable[m] (μ[loss | m]) := stronglyMeasurable_condExp
  have hmean0 : ∀ᵐ ω ∂μ, 0 ≤ μ[loss | m] ω := by
    apply condExp_nonneg
    filter_upwards [hbound] with ω hω
    exact hω.1
  have hmean1 : ∀ᵐ ω ∂μ, μ[loss | m] ω ≤ 1 := by
    apply condExp_le_nonneg_const (by norm_num)
    filter_upwards [hbound] with ω hω
    exact hω.2
  apply conditional_hoeffding (mΩ := mΩ) μ m hm (fun ω => loss ω - μ[loss | m] ω)
    (fun ω => -μ[loss | m] ω)
  · exact hloss.sub ((hmean.mono hm).measurable)
  · exact hmean.neg.measurable
  · filter_upwards [hbound, hmean0, hmean1] with ω h h0 h1
    constructor <;> linarith [h.1, h.2]
  · filter_upwards [hbound] with ω h
    constructor <;> linarith [h.1, h.2]
  · apply stronglyMeasurable_condExp.ae_eq_trim_of_stronglyMeasurable hm stronglyMeasurable_zero
    have he := condExp_sub hi (integrable_condExp (μ := μ) (m := m) (f := loss)) m
    have hfix := condExp_of_stronglyMeasurable hm hmean
      (integrable_condExp (μ := μ) (m := m) (f := loss))
    filter_upwards [he] with ω hω
    change μ[loss - μ[loss | m] | m] ω = 0
    simpa [hfix] using hω

noncomputable def varianceProxy (w : ℝ) : ℝ≥0 := ⟨w ^ 2, sq_nonneg w⟩ * (1 / 4)

theorem weighted_bounded_loss_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (loss : Ω → ℝ) (w : ℝ)
    (hloss : @Measurable Ω ℝ mΩ _ loss)
    (hbound : ∀ᵐ ω ∂μ, loss ω ∈ Set.Icc (0 : ℝ) 1) :
    HasCondSubgaussianMGF m hm (fun ω => w * (loss ω - μ[loss | m] ω))
      (varianceProxy w) μ := by
  exact Kernel.HasSubgaussianMGF.const_mul
    (bounded_loss_conditional (mΩ := mΩ) μ m hm loss hloss hbound) w

/-- Index zero has no earlier filtration and is centered by its unconditional mean. -/
noncomputable def increments (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (loss : ℕ → Ω → ℝ) (w : ℕ → ℝ) : ℕ → Ω → ℝ
  | 0, ω => w 0 * (loss 0 ω - μ[loss 0])
  | i + 1, ω => w (i + 1) * (loss (i + 1) ω - μ[loss (i + 1) | ℱ i] ω)

/-- Fixed-time tail for bounded adapted losses, without conditional-MGF premises. -/
theorem fixed_time_bounded_losses (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (loss : ℕ → Ω → ℝ) (w : ℕ → ℝ) (n : ℕ)
    (hadapt : StronglyAdapted ℱ loss)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, loss i ω ∈ Set.Icc (0 : ℝ) 1)
    (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |∑ i ∈ Finset.range n, increments μ ℱ loss w i ω|} ≤
      2 * Real.exp (-a ^ 2 / (2 * ∑ i ∈ Finset.range n, (varianceProxy (w i) : ℝ))) := by
  apply AnytimeDemand.conditional_two_sided μ ℱ (increments μ ℱ loss w)
    (fun i => varianceProxy (w i)) n
  · intro i
    cases i with
    | zero =>
      change StronglyMeasurable[ℱ 0] (fun ω => w 0 * (loss 0 ω - μ[loss 0]))
      exact stronglyMeasurable_const.mul ((hadapt 0).sub stronglyMeasurable_const)
    | succ i =>
      have hc : StronglyMeasurable[ℱ (i + 1)] (μ[loss (i + 1) | ℱ i]) :=
        stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ i))
      change StronglyMeasurable[ℱ (i + 1)] (fun ω => w (i + 1) *
        (loss (i + 1) ω - μ[loss (i + 1) | ℱ i] ω))
      exact stronglyMeasurable_const.mul ((hadapt (i + 1)).sub hc)
  · have hl := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := (0 : ℝ)) (b := 1)
      (((hadapt 0).mono (ℱ.le 0)).measurable.aemeasurable) (hbound 0)
    change HasSubgaussianMGF (fun ω => w 0 * (loss 0 ω - μ[loss 0])) (varianceProxy (w 0)) μ
    convert hl.const_mul (w 0) using 1; norm_num [varianceProxy]
  · intro i hi
    exact weighted_bounded_loss_conditional (mΩ := mΩ) μ (ℱ i) (ℱ.le i) (loss (i + 1))
      (w (i + 1)) (((hadapt (i + 1)).mono (ℱ.le (i + 1))).measurable) (hbound (i + 1))
  · exact ha

/-- The same bound in the usual Hoeffding form, including zero total squared weight. -/
theorem fixed_time_hoeffding (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (loss : ℕ → Ω → ℝ) (w : ℕ → ℝ) (n : ℕ)
    (hadapt : StronglyAdapted ℱ loss)
    (hbound : ∀ i, ∀ᵐ ω ∂μ, loss i ω ∈ Set.Icc (0 : ℝ) 1)
    (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |∑ i ∈ Finset.range n, increments μ ℱ loss w i ω|} ≤
      2 * Real.exp (-2 * a ^ 2 / ∑ i ∈ Finset.range n, w i ^ 2) := by
  have h := fixed_time_bounded_losses μ ℱ loss w n hadapt hbound a ha
  have hden : 2 * ∑ i ∈ Finset.range n, (varianceProxy (w i) : ℝ) =
      (∑ i ∈ Finset.range n, w i ^ 2) / 2 := by
    have hp (i : ℕ) : (varianceProxy (w i) : ℝ) = w i ^ 2 / 4 := by
      unfold varianceProxy
      change w i ^ 2 * ((1 / 4 : ℝ≥0) : ℝ) = w i ^ 2 / 4
      norm_num [div_eq_mul_inv]
    simp_rw [hp, ← Finset.sum_div]
    ring
  rw [hden] at h
  have heq : -a ^ 2 / ((∑ i ∈ Finset.range n, w i ^ 2) / 2) =
      -2 * a ^ 2 / (∑ i ∈ Finset.range n, w i ^ 2) := by
    rw [div_div_eq_mul_div]
    ring
  rwa [heq] at h

#print axioms fixed_time_hoeffding
#print axioms fixed_time_bounded_losses
#print axioms conditional_hoeffding
#print axioms bounded_loss_conditional
end TaskMemManuscript.ConditionalHoeffding
