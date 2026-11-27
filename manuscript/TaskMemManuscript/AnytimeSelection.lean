import TaskMemManuscript.ConditionalHoeffding

/-! Simultaneous concentration and selection for deterministic weight rows.
The positive time t is represented by n + 1. The time budget is
δ / (t * (t + 1)); the radius uses the natural logarithm.
Compression, numerical encoding, and approximate selection are pathwise
premises, not verified implementations. No upper bound on the radius is needed. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace TaskMemManuscript.AnytimeSelection

noncomputable def budget (δ : ℝ) (n : ℕ) : ℝ :=
  δ / (((n : ℝ) + 1) * ((n : ℝ) + 2))

noncomputable def radius (δ : ℝ) (M : ℕ) (n : ℕ) (q : ℝ) : ℝ :=
  Real.sqrt (q * Real.log (2 * M / budget δ n) / 2)

theorem budget_partial (δ : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, budget δ i) = δ * n / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [budget, Nat.cast_add, Nat.cast_one]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem budget_sum_le (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑' n, ENNReal.ofReal (budget δ n)) ≤ ENNReal.ofReal δ := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    rw [budget_partial]
    have h : 0 < (n : ℝ) + 1 := by positivity
    apply (div_le_iff₀ h).2
    nlinarith
  · intro i hi
    unfold budget; positivity

/-- The time index n represents the positive time t = n + 1. -/
theorem radius_explicit (δ : ℝ) (M n : ℕ) (q : ℝ) :
    radius δ M n q = Real.sqrt (q * Real.log
      (2 * (M : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) / δ) / 2) := by
  unfold radius budget
  congr 2
  congr 1
  field_simp

theorem squares_pos (n : ℕ) (w : ℕ → ℝ)
    (hnorm : ∑ i ∈ Finset.range n, w i = 1) :
    0 < ∑ i ∈ Finset.range n, w i ^ 2 := by
  have hnon : 0 ≤ ∑ i ∈ Finset.range n, w i ^ 2 := Finset.sum_nonneg fun i hi => sq_nonneg _
  refine lt_of_le_of_ne hnon ?_
  intro hz
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => sq_nonneg (w i))).mp hz.symm
  have : (∑ i ∈ Finset.range n, w i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have := hall i hi
    nlinarith [sq_nonneg (w i)]
  linarith

theorem radius_tail (δ : ℝ) (M n : ℕ) (q : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hM : 0 < M) (hq : 0 < q) :
    2 * Real.exp (-2 * (radius δ M n q) ^ 2 / q) = budget δ n / M := by
  have hb : 0 < budget δ n := by unfold budget; positivity
  have hb1 : budget δ n ≤ 1 := by
    unfold budget
    have hd : 1 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 2) := by
      have hn : (0 : ℝ) ≤ n := by positivity
      nlinarith
    exact (div_le_one₀ (by positivity)).2 (le_trans hδ1 hd)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx : 1 ≤ 2 * (M : ℝ) / budget δ n := by
    apply (le_div_iff₀ hb).2
    nlinarith
  have hxpos : 0 < 2 * (M : ℝ) / budget δ n := lt_of_lt_of_le zero_lt_one hx
  have hl : 0 ≤ Real.log (2 * (M : ℝ) / budget δ n) := Real.log_nonneg hx
  have hs : (radius δ M n q) ^ 2 = q * Real.log (2 * M / budget δ n) / 2 := by
    unfold radius
    apply Real.sq_sqrt
    positivity
  rw [hs]
  have he : -2 * (q * Real.log (2 * ↑M / budget δ n) / 2) / q =
      -Real.log (2 * ↑M / budget δ n) := by field_simp
  rw [he, Real.exp_neg, Real.exp_log hxpos]
  have hm : (M : ℝ) ≠ 0 := by positivity
  field_simp

variable {Ω Θ : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Fintype Θ] [Nonempty Θ]

noncomputable def deviation (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ)
    (n : ℕ) (θ : Θ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    ConditionalHoeffding.increments μ ℱ (loss θ) (weights (n + 1)) i ω

noncomputable def badAt (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ : ℝ) (n : ℕ) : Set Ω :=
  ⋃ θ : Θ, {ω | radius δ (Fintype.card Θ) n
      (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))) ≤
        |deviation μ ℱ loss weights n θ ω|}

theorem badAt_le (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hadapt : ∀ θ, StronglyAdapted ℱ (loss θ))
    (hbound : ∀ θ i, ∀ᵐ ω ∂μ, loss θ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hnorm : ∀ n, ∑ i ∈ Finset.range (n + 1), weights (n + 1) i = 1) (n : ℕ) :
    μ (badAt μ ℱ loss weights δ n) ≤ ENNReal.ofReal (budget δ n) := by
  classical
  let q := AnytimeDemand.weightSquares (n + 1) (weights (n + 1))
  have hq : 0 < q := squares_pos _ _ (hnorm n)
  have hm : 0 < Fintype.card Θ := Fintype.card_pos
  have hs (θ : Θ) : μ {ω | radius δ (Fintype.card Θ) n q ≤
      |deviation μ ℱ loss weights n θ ω|} ≤
      ENNReal.ofReal (budget δ n / Fintype.card Θ) := by
    have ht := ConditionalHoeffding.fixed_time_hoeffding μ ℱ (loss θ) (weights (n + 1))
      (n + 1) (hadapt θ) (hbound θ) (radius δ (Fintype.card Θ) n q) (Real.sqrt_nonneg _)
    change μ.real {ω | radius δ (Fintype.card Θ) n q ≤
      |deviation μ ℱ loss weights n θ ω|} ≤
      2 * Real.exp (-2 * (radius δ (Fintype.card Θ) n q) ^ 2 / q) at ht
    rw [radius_tail δ _ n q hδ hδ1 hm hq] at ht
    have he := ENNReal.ofReal_le_ofReal ht
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] at he
    exact he
  calc
    _ ≤ ∑ θ : Θ, μ {ω | radius δ (Fintype.card Θ) n q ≤
        |deviation μ ℱ loss weights n θ ω|} := measure_iUnion_fintype_le μ _
    _ ≤ ∑ _θ : Θ, ENNReal.ofReal (budget δ n / Fintype.card Θ) :=
      Finset.sum_le_sum fun θ _ => hs θ
    _ = ENNReal.ofReal (budget δ n) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1
        have hm' : (Fintype.card Θ : ℝ) ≠ 0 := by positivity
        field_simp
      · intro θ hθ
        unfold budget
        positivity

theorem anytime_concentration (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hadapt : ∀ θ, StronglyAdapted ℱ (loss θ))
    (hbound : ∀ θ i, ∀ᵐ ω ∂μ, loss θ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hnorm : ∀ n, ∑ i ∈ Finset.range (n + 1), weights (n + 1) i = 1) :
    μ (⋃ n, badAt μ ℱ loss weights δ n) ≤ ENNReal.ofReal δ := by
  exact AnytimeDemand.anytime_union μ _ _ _
    (badAt_le μ ℱ loss weights δ hδ hδ1 hadapt hbound hnorm)
    (budget_sum_le δ hδ.le)

noncomputable def conditionalRisk (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (θ : Θ) : ℕ → Ω → ℝ
  | 0, _ => μ[loss θ 0]
  | i + 1, ω => μ[loss θ (i + 1) | ℱ i] ω

noncomputable def weightedRisk (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ)
    (n : ℕ) (θ : Θ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), weights (n + 1) i * conditionalRisk μ ℱ loss θ i ω

noncomputable def weightedLoss (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ)
    (n : ℕ) (θ : Θ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), weights (n + 1) i * loss θ i ω

omit [StandardBorelSpace Ω] [Fintype Θ] [Nonempty Θ] in
theorem deviation_eq (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ)
    (n : ℕ) (θ : Θ) (ω : Ω) :
    deviation μ ℱ loss weights n θ ω =
      weightedLoss loss weights n θ ω - weightedRisk μ ℱ loss weights n θ ω := by
  unfold deviation weightedLoss weightedRisk
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  cases i <;> simp [ConditionalHoeffding.increments, conditionalRisk, mul_sub]

omit [StandardBorelSpace Ω] [Nonempty Θ] in
/-- The deterministic selection step holds on each sample path where drift,
compression, encoding, approximate choice, and simultaneous concentration hold. -/
theorem selection_on_path (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ v : ℝ)
    (compressed encoded : ℕ → Ω → Θ → ℝ) (quant precision ξ : ℕ → Ω → ℝ)
    (chosen best : ℕ → Ω → Θ) (ω : Ω)
    (hw : ∀ n i, i ∈ Finset.range (n + 1) → 0 ≤ weights (n + 1) i)
    (hnorm : ∀ n, ∑ i ∈ Finset.range (n + 1), weights (n + 1) i = 1)
    (hdrift : ∀ θ i, |conditionalRisk μ ℱ loss θ (i + 1) ω -
      conditionalRisk μ ℱ loss θ i ω| ≤ v)
    (hnoise : ∀ n θ, |deviation μ ℱ loss weights n θ ω| ≤
      radius δ (Fintype.card Θ) n (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))))
    (hquant : ∀ n θ, |weightedLoss loss weights n θ ω - compressed n ω θ| ≤ quant n ω)
    (hprecision : ∀ n θ, |compressed n ω θ - encoded n ω θ| ≤ precision n ω)
    (hchoice : ∀ n, encoded n ω (chosen n ω) ≤ encoded n ω (best n ω) + ξ n ω)
    (n : ℕ) :
    conditionalRisk μ ℱ loss (chosen n ω) (n + 1) ω -
      conditionalRisk μ ℱ loss (best n ω) (n + 1) ω ≤
      AnytimeDemand.selectionRadius v (AnytimeDemand.meanNextAge (n + 1) (weights (n + 1)))
        (radius δ (Fintype.card Θ) n (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))))
        (quant n ω) (precision n ω) (ξ n ω) := by
  apply AnytimeDemand.selection_of_four_errors
    (fun θ => conditionalRisk μ ℱ loss θ (n + 1) ω)
    (fun θ => weightedRisk μ ℱ loss weights n θ ω)
    (fun θ => weightedLoss loss weights n θ ω)
    (compressed n ω) (encoded n ω) (chosen n ω) (best n ω)
  · intro θ
    have h := AnytimeDemand.conditional_weighted_drift (n + 1) (weights (n + 1))
      (fun i => conditionalRisk μ ℱ loss θ i ω) v (hw n) (hnorm n) (hdrift θ)
    simpa [weightedRisk, CausalMemory.Demand.weightedSum, mul_comm] using h
  · intro θ
    have h := hnoise n θ
    rw [deviation_eq] at h
    simpa [abs_sub_comm] using h
  · exact hquant n
  · exact hprecision n
  · exact hchoice n

/-- Simultaneous statistical selection. Compression and optimization are
pathwise assumptions; this theorem does not verify a numerical logger. -/
theorem anytime_selection (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (loss : Θ → ℕ → Ω → ℝ) (weights : ℕ → ℕ → ℝ) (δ v : ℝ)
    (compressed encoded : ℕ → Ω → Θ → ℝ) (quant precision ξ : ℕ → Ω → ℝ)
    (chosen best : ℕ → Ω → Θ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hadapt : ∀ θ, StronglyAdapted ℱ (loss θ))
    (hbound : ∀ θ i, ∀ᵐ ω ∂μ, loss θ i ω ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ n i, i ∈ Finset.range (n + 1) → 0 ≤ weights (n + 1) i)
    (hnorm : ∀ n, ∑ i ∈ Finset.range (n + 1), weights (n + 1) i = 1)
    (hpath : ∀ᵐ ω ∂μ,
      (∀ θ i, |conditionalRisk μ ℱ loss θ (i + 1) ω -
        conditionalRisk μ ℱ loss θ i ω| ≤ v) ∧
      (∀ n θ, |weightedLoss loss weights n θ ω - compressed n ω θ| ≤ quant n ω) ∧
      (∀ n θ, |compressed n ω θ - encoded n ω θ| ≤ precision n ω) ∧
      (∀ n, encoded n ω (chosen n ω) ≤ encoded n ω (best n ω) + ξ n ω)) :
    μ (⋃ n, {ω | AnytimeDemand.selectionRadius v
      (AnytimeDemand.meanNextAge (n + 1) (weights (n + 1)))
      (radius δ (Fintype.card Θ) n (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))))
      (quant n ω) (precision n ω) (ξ n ω) <
      conditionalRisk μ ℱ loss (chosen n ω) (n + 1) ω -
      conditionalRisk μ ℱ loss (best n ω) (n + 1) ω}) ≤ ENNReal.ofReal δ := by
  apply (measure_mono_ae ?_).trans (anytime_concentration μ ℱ loss weights δ hδ hδ1 hadapt hbound hnorm)
  filter_upwards [hpath] with ω hp
  intro hfail
  by_contra hgood
  have hnoise : ∀ n θ, |deviation μ ℱ loss weights n θ ω| ≤
      radius δ (Fintype.card Θ) n (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))) := by
    intro n θ
    have hnot : ω ∉ badAt μ ℱ loss weights δ n := by
      intro hn
      exact hgood (Set.mem_iUnion.mpr ⟨n, hn⟩)
    have hn : ¬ radius δ (Fintype.card Θ) n
        (AnytimeDemand.weightSquares (n + 1) (weights (n + 1))) ≤
        |deviation μ ℱ loss weights n θ ω| := by
      intro hn
      apply hnot
      exact Set.mem_iUnion.mpr ⟨θ, hn⟩
    exact le_of_lt (lt_of_not_ge hn)
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hfail
  exact (not_lt_of_ge (selection_on_path μ ℱ loss weights δ v compressed encoded
    quant precision ξ chosen best ω hw hnorm hp.1 hnoise hp.2.1 hp.2.2.1 hp.2.2.2 n)) hn

#print axioms budget_sum_le
#print axioms radius_explicit
#print axioms radius_tail
#print axioms anytime_concentration
#print axioms selection_on_path
#print axioms anytime_selection
end TaskMemManuscript.AnytimeSelection
