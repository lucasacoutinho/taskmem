import TaskMemManuscript.AnytimeSelection

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace TaskMemManuscript.SelectionCertificate

open AnytimeSelection

noncomputable def budget (δ : ℝ) (s : ℕ) (n : ℕ) : ℝ :=
  δ * s / (((s : ℝ) + n) * ((s : ℝ) + n + 1))

noncomputable def radius (δ : ℝ) (s M n : ℕ) (q : ℝ) : ℝ :=
  Real.sqrt (q * Real.log (2 * M / budget δ s n) / 2)

theorem budget_partial (δ : ℝ) (s n : ℕ) (hs : 0 < s) :
    (∑ i ∈ Finset.range n, budget δ s i) = δ * n / (s + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [budget, Nat.cast_add, Nat.cast_one]
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have h1 : (s : ℝ) + n ≠ 0 := by positivity
    have h2 : (s : ℝ) + n + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem budget_sum_le (δ : ℝ) (s : ℕ) (hδ : 0 ≤ δ) (hs : 0 < s) :
    (∑' n, ENNReal.ofReal (budget δ s n)) ≤ ENNReal.ofReal δ := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    rw [budget_partial δ s n hs]
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hd : 0 < (s : ℝ) + n := by positivity
    apply (div_le_iff₀ hd).2
    nlinarith
  · intro i hi
    unfold budget
    positivity

theorem budget_one (δ : ℝ) (n : ℕ) : budget δ 1 n = AnytimeSelection.budget δ n := by
  simp only [budget, AnytimeSelection.budget, Nat.cast_one, mul_one]
  congr 1; ring

theorem radius_tail (δ : ℝ) (s M n : ℕ) (q : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s) (hM : 0 < M) (hq : 0 < q) :
    2 * Real.exp (-2 * (radius δ s M n q) ^ 2 / q) = budget δ s n / M := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hb : 0 < budget δ s n := by unfold budget; positivity
  have hb1 : budget δ s n ≤ 1 := by
    unfold budget
    apply (div_le_one₀ (by positivity)).2
    have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ1) (le_of_lt hs')]
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx : 1 ≤ 2 * (M : ℝ) / budget δ s n := by
    apply (le_div_iff₀ hb).2
    nlinarith
  have hxpos : 0 < 2 * (M : ℝ) / budget δ s n := lt_of_lt_of_le zero_lt_one hx
  have hl : 0 ≤ Real.log (2 * (M : ℝ) / budget δ s n) := Real.log_nonneg hx
  have hsq : (radius δ s M n q) ^ 2 = q * Real.log (2 * M / budget δ s n) / 2 := by
    unfold radius
    apply Real.sq_sqrt
    positivity
  rw [hsq]
  have he : -2 * (q * Real.log (2 * ↑M / budget δ s n) / 2) / q =
      -Real.log (2 * ↑M / budget δ s n) := by field_simp
  rw [he, Real.exp_neg, Real.exp_log hxpos]
  have hm : (M : ℝ) ≠ 0 := by positivity
  field_simp

variable {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Fintype Θ] [Nonempty Θ]

noncomputable def badAt (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ : ℝ) (s n : ℕ) : Set Ω :=
  ⋃ θ : Θ, {ω | radius δ s (Fintype.card Θ) n
      (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))) ≤
        |deviation μ ℱ loss weights n θ ω|}

theorem badAt_le (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ : ℝ) (s : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s)
    (hadapt : ∀ θ, StronglyAdapted ℱ (loss θ))
    (hbound : ∀ θ i, ∀ᵐ ω ∂μ, loss θ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hnorm : ∀ n, ∑ i ∈ Finset.range (n + 1), weights (n + 1) i = 1) (n : ℕ) :
    μ (badAt μ ℱ loss weights δ s n) ≤ ENNReal.ofReal (budget δ s n) := by
  classical
  let q := AnytimeDemand.weightSquares (n + 1) (weights (n + 1))
  have hq : 0 < q := squares_pos _ _ (hnorm n)
  have hm : 0 < Fintype.card Θ := Fintype.card_pos
  have ht (θ : Θ) : μ {ω | radius δ s (Fintype.card Θ) n q ≤
      |deviation μ ℱ loss weights n θ ω|} ≤
      ENNReal.ofReal (budget δ s n / Fintype.card Θ) := by
    have h := ConditionalHoeffding.fixed_time_hoeffding μ ℱ (loss θ) (weights (n + 1))
      (n + 1) (hadapt θ) (hbound θ) (radius δ s (Fintype.card Θ) n q) (Real.sqrt_nonneg _)
    change μ.real {ω | radius δ s (Fintype.card Θ) n q ≤
      |deviation μ ℱ loss weights n θ ω|} ≤
      2 * Real.exp (-2 * (radius δ s (Fintype.card Θ) n q) ^ 2 / q) at h
    rw [radius_tail δ s _ n q hδ hδ1 hs hm hq] at h
    have he := ENNReal.ofReal_le_ofReal h
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at he
    exact he
  calc
    _ ≤ ∑ θ : Θ, μ {ω | radius δ s (Fintype.card Θ) n q ≤
        |deviation μ ℱ loss weights n θ ω|} := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _θ : Θ, ENNReal.ofReal (budget δ s n / Fintype.card Θ) :=
      Finset.sum_le_sum fun θ _ => ht θ
    _ = ENNReal.ofReal (budget δ s n) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        have hm' : (Fintype.card Θ : ℝ) ≠ 0 := by positivity
        field_simp
      · intro θ hθ
        unfold budget
        positivity

theorem anytime_concentration (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ : ℝ) (s : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s)
    (hadapt : ∀ θ, StronglyAdapted ℱ (loss θ))
    (hbound : ∀ θ i, ∀ᵐ ω ∂μ, loss θ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hnorm : ∀ n, ∑ i ∈ Finset.range (n + 1), weights (n + 1) i = 1) :
    μ (⋃ n, badAt μ ℱ loss weights δ s n) ≤ ENNReal.ofReal δ := by
  exact AnytimeDemand.anytime_union μ _ _ _
    (badAt_le μ ℱ loss weights δ s hδ hδ1 hs hadapt hbound hnorm)
    (budget_sum_le δ s hδ.le hs)

noncomputable def totalRadius (δ v : ℝ) (s M n : ℕ) (weights : ℕ → ℕ → ℝ) : ℝ :=
  radius δ s M n (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))) +
    v * AnytimeDemand.meanNextAge (n + 1) (weights (n + 1))

omit [StandardBorelSpace Ω] [Fintype Θ] [Nonempty Θ] in
theorem coverage_on_path (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ v : ℝ) (s M : ℕ) (ω : Ω)
    (hw : ∀ n i, i ∈ Finset.range (n + 1) → 0 ≤ weights (n + 1) i)
    (hnorm : ∀ n, ∑ i ∈ Finset.range (n + 1), weights (n + 1) i = 1)
    (hdrift : ∀ θ i, |conditionalRisk μ ℱ loss θ (i + 1) ω -
      conditionalRisk μ ℱ loss θ i ω| ≤ v)
    (hnoise : ∀ n θ, |deviation μ ℱ loss weights n θ ω| ≤
      radius δ s M n (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))))
    (n : ℕ) (θ : Θ) :
    |weightedLoss loss weights n θ ω - conditionalRisk μ ℱ loss θ (n + 1) ω| ≤
      totalRadius δ v s M n weights := by
  have hd := AnytimeDemand.conditional_weighted_drift (n + 1) (weights (n + 1))
      (fun i => conditionalRisk μ ℱ loss θ i ω) v (hw n) (hnorm n) (hdrift θ)
  have hn := hnoise n θ
  rw [deviation_eq] at hn
  have hd' : |conditionalRisk μ ℱ loss θ (n + 1) ω -
      weightedRisk μ ℱ loss weights n θ ω| ≤
      AnytimeDemand.meanNextAge (n + 1) (weights (n + 1)) * v := by
    simpa [weightedRisk, CausalMemory.Demand.weightedSum] using hd
  have ht := abs_sub_le (weightedLoss loss weights n θ ω)
    (weightedRisk μ ℱ loss weights n θ ω) (conditionalRisk μ ℱ loss θ (n + 1) ω)
  rw [abs_sub_comm (weightedRisk μ ℱ loss weights n θ ω)] at ht
  unfold totalRadius
  linarith

/-- The data-dependent certificate is valid for every pair, including equal pairs. -/
noncomputable def excessBound {Θ : Type*} (raw : Θ → ℝ) (r : ℝ) (c a : Θ) : ℝ := by
  classical
  exact if c = a then 0 else max 0 (min 1 (raw c + r) - max 0 (raw a - r))

omit [StandardBorelSpace Ω] [Fintype Θ] [Nonempty Θ] in
theorem excess_on_path (truth raw : Θ → ℝ) (r : ℝ) (c a : Θ)
    (htruth : ∀ θ, truth θ ∈ Set.Icc (0 : ℝ) 1)
    (hcover : ∀ θ, |raw θ - truth θ| ≤ r) :
    truth c - truth a ≤ excessBound raw r c a := by
  classical
  by_cases h : c = a
  · simp [excessBound, h]
  · have hc := (abs_le.mp (hcover c)).1
    have ha := (abs_le.mp (hcover a)).2
    have hc' : truth c ≤ min 1 (raw c + r) := le_min (htruth c).2 (by linarith)
    have ha' : max 0 (raw a - r) ≤ truth a := max_le (htruth a).1 (by linarith)
    unfold excessBound
    simp only [h, ↓reduceIte]
    exact le_trans (by linarith) (le_max_right _ _)

omit [StandardBorelSpace Ω] [Nonempty Θ] in
/-- Bounded losses have simultaneous almost-sure bounds on their next conditional risks. -/
theorem conditional_risk_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (loss : Θ → ℕ → Ω → ℝ)
    (hbound : ∀ θ i, ∀ᵐ ω ∂μ, loss θ i ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂μ, ∀ n θ, conditionalRisk μ ℱ loss θ (n + 1) ω ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro θ
  have h0 : ∀ᵐ ω ∂μ, 0 ≤ μ[loss θ (n + 1) | ℱ n] ω := by
    apply condExp_nonneg
    filter_upwards [hbound θ (n + 1)] with ω hω
    exact hω.1
  have h1 : ∀ᵐ ω ∂μ, μ[loss θ (n + 1) | ℱ n] ω ≤ 1 := by
    apply condExp_le_nonneg_const (by norm_num)
    filter_upwards [hbound θ (n + 1)] with ω hω
    exact hω.2
  filter_upwards [h0, h1] with ω h0 h1
  exact ⟨h0, h1⟩

/-- Coverage holds simultaneously for all candidates and all positive times. -/
theorem anytime_coverage (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ v : ℝ) (s : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s)
    (hadapt : ∀ θ, StronglyAdapted ℱ (loss θ))
    (hbound : ∀ θ i, ∀ᵐ ω ∂μ, loss θ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ n i, i ∈ Finset.range (n + 1) → 0 ≤ weights (n + 1) i)
    (hnorm : ∀ n, ∑ i ∈ Finset.range (n + 1), weights (n + 1) i = 1)
    (hdrift : ∀ᵐ ω ∂μ, ∀ θ i, |conditionalRisk μ ℱ loss θ (i + 1) ω -
      conditionalRisk μ ℱ loss θ i ω| ≤ v) :
    μ {ω | ∃ n θ, totalRadius δ v s (Fintype.card Θ) n weights <
      |weightedLoss loss weights n θ ω - conditionalRisk μ ℱ loss θ (n + 1) ω|} ≤
      ENNReal.ofReal δ := by
  apply (measure_mono_ae ?_).trans
    (anytime_concentration μ ℱ loss weights δ s hδ hδ1 hs hadapt hbound hnorm)
  filter_upwards [hdrift] with ω hd
  intro hf
  by_contra hg
  have hn : ∀ n θ, |deviation μ ℱ loss weights n θ ω| ≤
      radius δ s (Fintype.card Θ) n
        (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))) := by
    intro n θ
    have hnot : ¬ radius δ s (Fintype.card Θ) n
        (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))) ≤
          |deviation μ ℱ loss weights n θ ω| := by
      intro h
      exact hg (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨θ, h⟩⟩)
    exact le_of_lt (lt_of_not_ge hnot)
  obtain ⟨n, θ, hf⟩ := hf
  exact (not_lt_of_ge (coverage_on_path μ ℱ loss weights δ v s (Fintype.card Θ) ω
    hw hnorm hd hn n θ)) hf

/-- A single high-probability event covers every time and every candidate pair. -/
theorem anytime_excess (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ v : ℝ) (s : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 < s)
    (hadapt : ∀ θ, StronglyAdapted ℱ (loss θ))
    (hbound : ∀ θ i, ∀ᵐ ω ∂μ, loss θ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ n i, i ∈ Finset.range (n + 1) → 0 ≤ weights (n + 1) i)
    (hnorm : ∀ n, ∑ i ∈ Finset.range (n + 1), weights (n + 1) i = 1)
    (hdrift : ∀ᵐ ω ∂μ, ∀ θ i, |conditionalRisk μ ℱ loss θ (i + 1) ω -
      conditionalRisk μ ℱ loss θ i ω| ≤ v) :
    μ {ω | ∃ n c a, excessBound (fun θ => weightedLoss loss weights n θ ω)
      (totalRadius δ v s (Fintype.card Θ) n weights) c a <
      conditionalRisk μ ℱ loss c (n + 1) ω - conditionalRisk μ ℱ loss a (n + 1) ω} ≤
      ENNReal.ofReal δ := by
  apply (measure_mono_ae ?_).trans
    (anytime_coverage μ ℱ loss weights δ v s hδ hδ1 hs hadapt hbound hw hnorm hdrift)
  filter_upwards [conditional_risk_bounds μ ℱ loss hbound] with ω hr
  intro hf
  by_contra hg
  have hc : ∀ n θ, |weightedLoss loss weights n θ ω -
      conditionalRisk μ ℱ loss θ (n + 1) ω| ≤
      totalRadius δ v s (Fintype.card Θ) n weights := by
    intro n θ
    exact le_of_not_gt (fun h => hg ⟨n, θ, h⟩)
  obtain ⟨n, c, a, hf⟩ := hf
  exact (not_lt_of_ge (excess_on_path
    (fun θ => conditionalRisk μ ℱ loss θ (n + 1) ω)
    (fun θ => weightedLoss loss weights n θ ω)
    (totalRadius δ v s (Fintype.card Θ) n weights) c a (hr n) (hc n))) hf

#print axioms budget_sum_le
#print axioms budget_one
#print axioms radius_tail
#print axioms anytime_concentration
#print axioms coverage_on_path
#print axioms excess_on_path
#print axioms conditional_risk_bounds
#print axioms anytime_coverage
#print axioms anytime_excess
end TaskMemManuscript.SelectionCertificate
