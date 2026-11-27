import Mathlib.Probability.Moments.SubGaussian
import CausalMemory.Demand

/-! Weighted Hoeffding concentration for bounded independent observations. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace CausalMemory.Concentration

variable {Ω ι : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- A single weighted sum has the usual one-sided Hoeffding tail. -/
theorem weighted_hoeffding_upper (s : Finset ι) (w : ι → ℝ) (X : ι → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hi : iIndepFun X μ) (hw : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | a ≤ ∑ i ∈ s, w i * (X i ω - ∫ ω, X i ω ∂μ)} ≤
      Real.exp (-2 * a ^ 2 / ∑ i ∈ s, w i ^ 2) := by
  let Y : ι → Ω → ℝ := fun i ω => w i * (X i ω - ∫ ω, X i ω ∂μ)
  let c : ι → NNReal := fun i => (‖w i‖₊ / 2) ^ 2
  have hind : iIndepFun Y μ := by
    have h := hi.comp (fun i x => w i * (x - ∫ ω, X i ω ∂μ))
      (fun i => by fun_prop)
    simpa [Y, Function.comp_def] using h
  have hsub : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ := by
    intro i _
    have hm : AEMeasurable (fun ω => w i * X i ω) μ := (hX i).const_mul _
    have hbound : ∀ᵐ ω ∂μ, w i * X i ω ∈ Set.Icc (0 : ℝ) (w i) := by
      filter_upwards [hb i] with ω h
      exact ⟨mul_nonneg (hw i) h.1, by nlinarith [mul_nonneg (hw i) (sub_nonneg.mpr h.2)]⟩
    have hs := hasSubgaussianMGF_of_mem_Icc (μ := μ) hm hbound
    convert hs using 1 <;> simp [Y, c, integral_const_mul, mul_sub]
  have ht := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub ha
  have hc : (∑ i ∈ s, (c i : ℝ)) = (∑ i ∈ s, w i ^ 2) / 4 := by
    simp only [c, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, NNReal.coe_ofNat]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hw _)]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  convert ht using 1
  congr 1
  rw [NNReal.coe_sum, hc]
  by_cases hs : ∑ i ∈ s, w i ^ 2 = 0
  · simp [hs]
  · field_simp
    ring

/-- Two-sided weighted Hoeffding bound. -/
theorem weighted_hoeffding_two_sided (s : Finset ι) (w : ι → ℝ) (X : ι → Ω → ℝ)
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1)
    (hi : iIndepFun X μ) (hw : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |∑ i ∈ s, w i * (X i ω - ∫ ω, X i ω ∂μ)|} ≤
      2 * Real.exp (-2 * a ^ 2 / ∑ i ∈ s, w i ^ 2) := by
  let Y : ι → Ω → ℝ := fun i ω => 1 - X i ω
  have hY : ∀ i, AEMeasurable (Y i) μ := fun i => (hX i).const_sub 1
  have hbY : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    filter_upwards [hb i] with ω h
    simp only [Y, Set.mem_Icc] at *
    constructor <;> linarith [h.1, h.2]
  have hiY : iIndepFun Y μ := by
    have h := hi.comp (fun _ x => 1 - x) (fun _ => by fun_prop)
    simpa [Y, Function.comp_def] using h
  have hup := weighted_hoeffding_upper μ s w X hX hb hi hw a ha
  have hlow := weighted_hoeffding_upper μ s w Y hY hbY hiY hw a ha
  have hy (i : ι) (ω : Ω) : Y i ω - ∫ ω, Y i ω ∂μ = -(X i ω - ∫ ω, X i ω ∂μ) := by
    have hint := Integrable.of_mem_Icc (0 : ℝ) 1 (hX i) (hb i)
    simp only [Y, integral_sub (integrable_const 1) hint, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  simp_rw [hy, mul_neg, Finset.sum_neg_distrib] at hlow
  have hset : {ω | a ≤ |∑ i ∈ s, w i * (X i ω - ∫ ω, X i ω ∂μ)|} ⊆
      {ω | a ≤ ∑ i ∈ s, w i * (X i ω - ∫ ω, X i ω ∂μ)} ∪
      {ω | a ≤ -(∑ i ∈ s, w i * (X i ω - ∫ ω, X i ω ∂μ))} := by
    intro ω h
    simp only [Set.mem_ofPred_eq, Set.mem_union] at *
    exact (le_abs.mp h).imp_right (fun hn => by linarith)
  calc
    _ ≤ μ.real ({ω | a ≤ ∑ i ∈ s, w i * (X i ω - ∫ ω, X i ω ∂μ)} ∪
      {ω | a ≤ -(∑ i ∈ s, w i * (X i ω - ∫ ω, X i ω ∂μ))}) := measureReal_mono hset
    _ ≤ μ.real {ω | a ≤ ∑ i ∈ s, w i * (X i ω - ∫ ω, X i ω ∂μ)} +
      μ.real {ω | a ≤ -(∑ i ∈ s, w i * (X i ω - ∫ ω, X i ω ∂μ))} := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-- Union bound for a fixed finite candidate family. Dependence between losses
of different candidates is allowed. -/
theorem finite_family_hoeffding {Θ : Type*} (s : Finset ι) (t : Finset Θ)
    (w : ι → ℝ) (X : Θ → ι → Ω → ℝ)
    (hX : ∀ θ ∈ t, ∀ i, AEMeasurable (X θ i) μ)
    (hb : ∀ θ ∈ t, ∀ i, ∀ᵐ ω ∂μ, X θ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∀ θ ∈ t, iIndepFun (X θ) μ) (hw : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | ∃ θ ∈ t, a ≤ |∑ i ∈ s, w i * (X θ i ω - ∫ ω, X θ i ω ∂μ)|} ≤
      (t.card : ℝ) * (2 * Real.exp (-2 * a ^ 2 / ∑ i ∈ s, w i ^ 2)) := by
  let bad : Θ → Set Ω := fun θ => {ω | a ≤ |∑ i ∈ s, w i * (X θ i ω - ∫ ω, X θ i ω ∂μ)|}
  have heq : {ω | ∃ θ ∈ t, a ≤ |∑ i ∈ s, w i * (X θ i ω - ∫ ω, X θ i ω ∂μ)|} =
      ⋃ θ ∈ t, bad θ := by
    ext ω
    simp [bad]
  rw [heq]
  calc
    _ ≤ ∑ θ ∈ t, μ.real (bad θ) := measureReal_biUnion_finset_le t bad
    _ ≤ ∑ _θ ∈ t, 2 * Real.exp (-2 * a ^ 2 / ∑ i ∈ s, w i ^ 2) := by
      apply Finset.sum_le_sum
      intro θ hθ
      exact weighted_hoeffding_two_sided μ s w (X θ) (hX θ hθ) (hb θ hθ) (hi θ hθ) hw a ha
    _ = _ := by simp

/-- The paper's finite-family confidence radius, written using the sum of
squared weights directly. -/
noncomputable def confidenceRadius (M : ℕ) (δ weightSquares : ℝ) : ℝ :=
  Real.sqrt (weightSquares * Real.log (2 * M / δ) / 2)

/-- Evaluating the finite-family tail at the logarithmic confidence radius. -/
theorem finite_family_confidence {Θ : Type*} (s : Finset ι) (t : Finset Θ)
    (w : ι → ℝ) (X : Θ → ι → Ω → ℝ)
    (hX : ∀ θ ∈ t, ∀ i, AEMeasurable (X θ i) μ)
    (hb : ∀ θ ∈ t, ∀ i, ∀ᵐ ω ∂μ, X θ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∀ θ ∈ t, iIndepFun (X θ) μ) (hw : ∀ i, 0 ≤ w i)
    (hM : 0 < t.card) (hweights : 0 < ∑ i ∈ s, w i ^ 2)
    (δ : ℝ) (hδ : 0 < δ) (hδone : δ ≤ 1) :
    μ.real {ω | ∃ θ ∈ t, confidenceRadius t.card δ (∑ i ∈ s, w i ^ 2) ≤
      |∑ i ∈ s, w i * (X θ i ω - ∫ ω, X θ i ω ∂μ)|} ≤ δ := by
  let M : ℝ := t.card
  let W : ℝ := ∑ i ∈ s, w i ^ 2
  have hM' : 1 ≤ M := by
    have hn : 1 ≤ t.card := hM
    change 1 ≤ (t.card : ℝ)
    exact_mod_cast hn
  have hW : W ≠ 0 := ne_of_gt hweights
  have hratio : 1 ≤ 2 * M / δ := (le_div_iff₀ hδ).2 (by nlinarith)
  have hlog : 0 ≤ Real.log (2 * M / δ) := Real.log_nonneg hratio
  have hinside : 0 ≤ W * Real.log (2 * M / δ) / 2 := by positivity
  have ha : 0 ≤ confidenceRadius t.card δ W := Real.sqrt_nonneg _
  have hsq : confidenceRadius t.card δ W ^ 2 = W * Real.log (2 * M / δ) / 2 := by
    exact Real.sq_sqrt hinside
  have hratio_pos : 0 < 2 * M / δ := by positivity
  have hexp : Real.exp (-2 * confidenceRadius t.card δ W ^ 2 / W) = δ / (2 * M) := by
    rw [hsq]
    have heq : -2 * (W * Real.log (2 * M / δ) / 2) / W = -Real.log (2 * M / δ) := by
      field_simp [hW]
    rw [heq, Real.exp_neg, Real.exp_log hratio_pos]
    field_simp
  have htail := finite_family_hoeffding μ s t w X hX hb hi hw _ ha
  change μ.real {ω | ∃ θ ∈ t, confidenceRadius t.card δ W ≤
    |∑ i ∈ s, w i * (X θ i ω - ∫ ω, X θ i ω ∂μ)|} ≤ _ at htail
  rw [hexp] at htail
  have hcalc : M * (2 * (δ / (2 * M))) = δ := by field_simp
  exact htail.trans_eq hcalc

/-- A normalized finite weight vector has positive sum of squares. -/
theorem weightSquares_pos (s : Finset ι) (w : ι → ℝ)
    (hnorm : ∑ i ∈ s, w i = 1) : 0 < ∑ i ∈ s, w i ^ 2 := by
  have hn : 0 ≤ ∑ i ∈ s, w i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  by_contra h
  have hz : ∑ i ∈ s, w i ^ 2 = 0 := le_antisymm (le_of_not_gt h) hn
  have hall : ∀ i ∈ s, w i = 0 := by
    intro i hi
    have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (w i))).1 hz i hi
    nlinarith [sq_nonneg (w i)]
  have : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero hall
  linarith

/-- A data-dependent representative and selector inherit the high-probability
selection bound. The candidate set, weights, and losses are fixed in advance;
independence is only across observations for each candidate. -/
theorem selection_high_probability {Θ Z : Type*} [PseudoMetricSpace Z]
    (s : Finset ι) (t : Finset Θ) (w age : ι → ℝ)
    (z : ι → Ω → Z) (rep : Ω → ι → Z) (loss : Θ → Z → ℝ)
    (truth : Θ → ℝ) (chosen : Ω → Θ) (best : Θ) (v L ξ δ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i ∈ s, w i = 1) (hL : 0 ≤ L)
    (hM : 0 < t.card)
    (hδ : 0 < δ) (hδone : δ ≤ 1)
    (hX : ∀ θ ∈ t, ∀ i, AEMeasurable (fun ω => loss θ (z i ω)) μ)
    (hb : ∀ θ ∈ t, ∀ i, ∀ᵐ ω ∂μ, loss θ (z i ω) ∈ Set.Icc (0 : ℝ) 1)
    (hi : ∀ θ ∈ t, iIndepFun (fun i ω => loss θ (z i ω)) μ)
    (hdrift : ∀ θ ∈ t, ∀ i ∈ s,
      |truth θ - ∫ ω, loss θ (z i ω) ∂μ| ≤ age i * v)
    (hlip : ∀ ω θ, θ ∈ t → ∀ i ∈ s,
      |loss θ (z i ω) - loss θ (rep ω i)| ≤ L * dist (z i ω) (rep ω i))
    (hbest : best ∈ t) (hchosen : ∀ ω, chosen ω ∈ t)
    (hchoice : ∀ ω, Demand.weightedSum s w (fun i => loss (chosen ω) (rep ω i)) ≤
      Demand.weightedSum s w (fun i => loss best (rep ω i)) + ξ) :
    μ.real {ω | 2 * (Demand.weightedSum s w age * v +
      confidenceRadius t.card δ (∑ i ∈ s, w i ^ 2) +
      L * Real.sqrt (Demand.distortion s w (fun i => z i ω) (rep ω))) + ξ <
        truth (chosen ω) - truth best} ≤ δ := by
  let η := confidenceRadius t.card δ (∑ i ∈ s, w i ^ 2)
  have hprob := finite_family_confidence μ s t w (fun θ i ω => loss θ (z i ω))
    hX hb hi hw hM (weightSquares_pos s w hnorm) δ hδ hδone
  refine (measureReal_mono ?_).trans hprob
  intro ω hfail
  by_contra hgood
  have hnoise (θ : {θ // θ ∈ t}) :
      |Demand.weightedSum s w (fun i => ∫ ω, loss θ.1 (z i ω) ∂μ) -
        Demand.weightedSum s w (fun i => loss θ.1 (z i ω))| ≤ η := by
    have hn : ¬ η ≤ |∑ i ∈ s, w i * (loss θ.1 (z i ω) - ∫ ω, loss θ.1 (z i ω) ∂μ)| := by
      intro hh
      exact hgood ⟨θ.1, θ.2, hh⟩
    have heq : Demand.weightedSum s w (fun i => ∫ ω, loss θ.1 (z i ω) ∂μ) -
        Demand.weightedSum s w (fun i => loss θ.1 (z i ω)) =
        -(∑ i ∈ s, w i * (loss θ.1 (z i ω) - ∫ ω, loss θ.1 (z i ω) ∂μ)) := by
      simp only [Demand.weightedSum, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [heq, abs_neg]
    exact le_of_lt (lt_of_not_ge hn)
  have hsel := Demand.selection_from_observations s w age (fun i => z i ω) (rep ω)
    (fun (θ : {θ // θ ∈ t}) => loss θ.1) (fun θ => truth θ.1)
    (fun i θ => ∫ ω, loss θ.1 (z i ω) ∂μ)
    (⟨chosen ω, hchosen ω⟩ : {θ // θ ∈ t}) (⟨best, hbest⟩ : {θ // θ ∈ t})
    v η L ξ (fun i hi => hw i) hnorm hL
    (fun θ i hi => hdrift θ.1 θ.2 i hi) hnoise
    (fun θ i hi => hlip ω θ.1 θ.2 i hi) (hchoice ω)
  exact (not_lt_of_ge hsel) hfail

end CausalMemory.Concentration
