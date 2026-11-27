import CausalMemory.Concentration

/-! Deterministic weights and the separate probabilistic and selection steps.
The conditional sub-Gaussian hypotheses below are a remaining bridge from
bounded conditional losses; they are not a hypothesis of a concentration tail. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace TaskMemManuscript.AnytimeDemand

def weightSquares (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, w i ^ 2

def meanNextAge (n : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, w i * (n - i : ℕ)

def riskRadius (drift age noise quant precision : ℝ) : ℝ :=
  drift * age + noise + quant + precision

def selectionRadius (drift age noise quant precision ξ : ℝ) : ℝ :=
  2 * riskRadius drift age noise quant precision + ξ

/-- Given separate bounds for drift, sampling, compression and encoding,
selection against an arbitrary comparator has the displayed excess bound. -/
theorem selection_of_four_errors {Θ : Type*} (truth mean empirical compressed encoded : Θ → ℝ)
    (chosen best : Θ) (drift age noise quant precision ξ : ℝ)
    (hd : ∀ θ, |truth θ - mean θ| ≤ drift * age)
    (hn : ∀ θ, |mean θ - empirical θ| ≤ noise)
    (hq : ∀ θ, |empirical θ - compressed θ| ≤ quant)
    (hp : ∀ θ, |compressed θ - encoded θ| ≤ precision)
    (hc : encoded chosen ≤ encoded best + ξ) :
    truth chosen - truth best ≤ selectionRadius drift age noise quant precision ξ := by
  have h₁ := (abs_le.mp (hd chosen)).2
  have h₂ := (abs_le.mp (hn chosen)).2
  have h₃ := (abs_le.mp (hq chosen)).2
  have h₄ := (abs_le.mp (hp chosen)).2
  have h₅ := (abs_le.mp (hd best)).1
  have h₆ := (abs_le.mp (hn best)).1
  have h₇ := (abs_le.mp (hq best)).1
  have h₈ := (abs_le.mp (hp best)).1
  dsimp [selectionRadius, riskRadius]
  linarith

/-- Executable rational arithmetic corresponding to the final bound assembly.
The square-root and logarithm upper-bound algorithms remain separate. -/
def rationalWeightSquares (weights : List ℚ) : ℚ :=
  (weights.map fun w => w * w).sum

def rationalSelectionBound (drift age noise quant precision ξ : ℚ) : ℚ :=
  min 1 (2 * (drift * age + noise + quant + precision) + ξ)

theorem rationalSelectionBound_le_one (drift age noise quant precision ξ : ℚ) :
    rationalSelectionBound drift age noise quant precision ξ ≤ 1 := min_le_left _ _

#eval rationalWeightSquares [1 / 4, 1 / 4, 1 / 2]
#eval rationalSelectionBound (1 / 2) (7 / 4) 0 0 0 0

/-- Exact spending at time t. Runtime accepts t ≥ 1. -/
def failureBudget (δ : ℚ) (t : ℕ) : ℚ := δ / ((t : ℚ) * ((t : ℚ) + 1))

/-- The first n time budgets telescope to δ n/(n+1). -/
theorem failureBudget_partial_sum (δ : ℚ) (n : ℕ) :
    (∑ i ∈ Finset.range n, failureBudget δ (i + 1)) = δ * n / (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [failureBudget, Nat.cast_add, Nat.cast_one]
    have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The loss range supplies a universal cap independently of concentration. -/
theorem selection_capped {Θ : Type*} (truth : Θ → ℝ) (chosen best : Θ) (B : ℝ)
    (hchosen : truth chosen ≤ 1) (hbest : 0 ≤ truth best)
    (hbound : truth chosen - truth best ≤ B) :
    truth chosen - truth best ≤ min 1 B := by
  exact le_min (by linarith) hbound

/-- Conditional MGF bounds for the increments imply a fixed-time, two-sided
Hoeffding-type tail. The parameters can be chosen as squared weights / 4. -/
theorem conditional_two_sided {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (Y : ℕ → Ω → ℝ) (c : ℕ → NNReal) (n : ℕ)
    (hadapted : StronglyAdapted ℱ Y) (h0 : HasSubgaussianMGF (Y 0) (c 0) μ)
    (hcond : ∀ i < n - 1, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (c (i + 1)) μ)
    (a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | a ≤ |∑ i ∈ Finset.range n, Y i ω|} ≤
      2 * Real.exp (-a ^ 2 / (2 * ∑ i ∈ Finset.range n, (c i : ℝ))) := by
  have hs := HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF hadapted h0 n hcond
  have hp := hs.measure_ge_le ha
  have hm := hs.neg.measure_ge_le ha
  have hset : {ω | a ≤ |∑ i ∈ Finset.range n, Y i ω|} ⊆
      {ω | a ≤ ∑ i ∈ Finset.range n, Y i ω} ∪
      {ω | a ≤ -(∑ i ∈ Finset.range n, Y i ω)} := by
    intro ω h
    simp only [Set.mem_ofPred_eq, Set.mem_union] at *
    exact (le_abs.mp h).imp_right (fun x => by linarith)
  calc
    _ ≤ μ.real ({ω | a ≤ ∑ i ∈ Finset.range n, Y i ω} ∪
      {ω | a ≤ -(∑ i ∈ Finset.range n, Y i ω)}) := measureReal_mono hset
    _ ≤ μ.real {ω | a ≤ ∑ i ∈ Finset.range n, Y i ω} +
      μ.real {ω | a ≤ -(∑ i ∈ Finset.range n, Y i ω)} := measureReal_union_le _ _
    _ ≤ _ := by simpa only [NNReal.coe_sum, Pi.neg_apply, two_mul] using (add_le_add hp hm)

/-- Countably many bad events have total probability bounded by their
summable ENNReal budgets, independently of any stopping rule. -/
theorem anytime_union {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (bad : ℕ → Set Ω) (budget : ℕ → ℝ≥0∞) (δ : ℝ≥0∞)
    (hbad : ∀ n, μ (bad n) ≤ budget n) (hsum : (∑' n, budget n) ≤ δ) :
    μ (⋃ n, bad n) ≤ δ := by
  exact (measure_iUnion_le bad).trans ((ENNReal.tsum_le_tsum hbad).trans hsum)

/-- One-step pathwise risk drift telescopes through a deterministic weight row.
Index 0 is the first observation and index n is the next conditional risk. -/
theorem conditional_weighted_drift (n : ℕ) (w risk : ℕ → ℝ) (v : ℝ)
    (hw : ∀ i ∈ Finset.range n, 0 ≤ w i)
    (hnorm : ∑ i ∈ Finset.range n, w i = 1)
    (hstep : ∀ i, |risk (i + 1) - risk i| ≤ v) :
    |risk n - CausalMemory.Demand.weightedSum (Finset.range n) w risk| ≤
      meanNextAge n w * v := by
  apply CausalMemory.Demand.weighted_drift (Finset.range n) w
    (fun i => (n - i : ℕ)) risk (risk n) v hw hnorm
  intro i hi
  have h := CausalMemory.Demand.drift_telescope risk v hstep i (n - i)
  have hin : i ≤ n := Nat.le_of_lt (Finset.mem_range.mp hi)
  rw [Nat.add_sub_of_le hin] at h
  exact h

example : weightSquares 2 (fun _ => 1 / 2) = 1 / 2 := by
  norm_num [weightSquares, Finset.sum_range_succ]

#print axioms selection_of_four_errors
#print axioms failureBudget_partial_sum
#print axioms selection_capped
#print axioms rationalSelectionBound_le_one
#print axioms conditional_two_sided
#print axioms anytime_union
#print axioms conditional_weighted_drift

end TaskMemManuscript.AnytimeDemand
