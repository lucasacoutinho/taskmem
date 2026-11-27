import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Pathwise demand-quantization and design-selection bounds. The probabilistic
concentration event is an input, not a proved weighted Hoeffding theorem. -/

namespace CausalMemory.Demand

open Finset
open scoped BigOperators

variable {ι Θ Z : Type*}

def weightedSum (s : Finset ι) (w x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * x i

def distortion [PseudoMetricSpace Z] (s : Finset ι) (w : ι → ℝ)
    (z c : ι → Z) : ℝ :=
  weightedSum s w (fun i => dist (z i) (c i) ^ 2)

/-- Aggregating observation weights by assignment produces exactly the
representative measure's risk. -/
theorem representative_mass_identity {κ : Type*} [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (w : ι → ℝ) (a : ι → κ)
    (c : κ → Z) (loss : Z → ℝ) (ha : ∀ i ∈ s, a i ∈ t) :
    (∑ j ∈ t, (∑ i ∈ s with a i = j, w i) * loss (c j)) =
      weightedSum s w (fun i => loss (c (a i))) := by
  calc
    _ = ∑ j ∈ t, ∑ i ∈ s with a i = j, w i * loss (c (a i)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hai : a i = j := (Finset.mem_filter.mp hi).2
      rw [hai]
    _ = _ := Finset.sum_fiberwise_of_maps_to ha _

/-- Weighted root-mean-square dominates the weighted mean of distances. -/
theorem weighted_mean_le_rms (s : Finset ι) (w d : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hnorm : ∑ i ∈ s, w i = 1)
    (hd : ∀ i ∈ s, 0 ≤ d i) :
    weightedSum s w d ≤ Real.sqrt (weightedSum s w (fun i => d i ^ 2)) := by
  have hsq : (weightedSum s w d) ^ 2 ≤ weightedSum s w (fun i => d i ^ 2) := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
      (f := w) (g := fun i => w i * d i ^ 2) (r := fun i => w i * d i)
      hw (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      (fun i hi => by nlinarith [sq_nonneg (w i), sq_nonneg (d i)])
    simpa [weightedSum, hnorm] using h
  have hnonneg : 0 ≤ weightedSum s w d :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hd i hi)
  have hdist : 0 ≤ weightedSum s w (fun i => d i ^ 2) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  nlinarith [Real.sq_sqrt hdist, Real.sqrt_nonneg (weightedSum s w (fun i => d i ^ 2))]

/-- The weights belong to observations; representatives may be fitted to the
same observations, since the result is pointwise. -/
theorem representative_risk_bound [PseudoMetricSpace Z]
    (s : Finset ι) (w : ι → ℝ) (z c : ι → Z) (loss : Z → ℝ) (L : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hnorm : ∑ i ∈ s, w i = 1)
    (hL : 0 ≤ L)
    (hlip : ∀ i ∈ s, |loss (z i) - loss (c i)| ≤ L * dist (z i) (c i)) :
    |weightedSum s w (fun i => loss (z i)) - weightedSum s w (fun i => loss (c i))|
      ≤ L * Real.sqrt (distortion s w z c) := by
  have htriangle : |weightedSum s w (fun i => loss (z i)) - weightedSum s w (fun i => loss (c i))|
      ≤ ∑ i ∈ s, w i * |loss (z i) - loss (c i)| := by
    rw [weightedSum, weightedSum, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      |∑ i ∈ s, w i * (loss (z i) - loss (c i))|
          ≤ ∑ i ∈ s, |w i * (loss (z i) - loss (c i))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, w i * |loss (z i) - loss (c i)| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i hi)]
  calc
    _ ≤ ∑ i ∈ s, w i * |loss (z i) - loss (c i)| := htriangle
    _ ≤ ∑ i ∈ s, w i * (L * dist (z i) (c i)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hlip i hi) (hw i hi)
    _ = L * weightedSum s w (fun i => dist (z i) (c i)) := by
      simp only [weightedSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ L * Real.sqrt (distortion s w z c) := by
      apply mul_le_mul_of_nonneg_left _ hL
      exact weighted_mean_le_rms s w _ hw hnorm (fun i hi => dist_nonneg)

/-- Selection needs only a bound on the difference of the two candidates'
errors. A common shift of all estimated risks cancels. -/
theorem selection_pairwise (truth estimate : Θ → ℝ) (chosen best : Θ) (ξ B : ℝ)
    (hchoice : estimate chosen ≤ estimate best + ξ)
    (hpair : (truth chosen - estimate chosen) - (truth best - estimate best) ≤ B) :
    truth chosen - truth best ≤ B + ξ := by linarith

/-- Centering deviations can be much tighter than bounding their magnitudes. -/
theorem selection_centered (truth estimate : Θ → ℝ) (chosen best : Θ) (ξ center radius : ℝ)
    (hchoice : estimate chosen ≤ estimate best + ξ)
    (hchosen : truth chosen - estimate chosen ≤ center + radius)
    (hbest : center - radius ≤ truth best - estimate best) :
    truth chosen - truth best ≤ 2 * radius + ξ := by linarith

/-- The usual paper bound, on an event where the three deviations are bounded. -/
theorem selection_three_errors (truth mean empirical compressed : Θ → ℝ)
    (chosen best : Θ) (drift noise quant ξ : ℝ)
    (hchoice : compressed chosen ≤ compressed best + ξ)
    (hd : ∀ θ, |truth θ - mean θ| ≤ drift)
    (hn : ∀ θ, |mean θ - empirical θ| ≤ noise)
    (hq : ∀ θ, |empirical θ - compressed θ| ≤ quant) :
    truth chosen - truth best ≤ 2 * (drift + noise + quant) + ξ := by
  have h₁ := (abs_le.mp (hd chosen)).2
  have h₂ := (abs_le.mp (hn chosen)).2
  have h₃ := (abs_le.mp (hq chosen)).2
  have h₄ := (abs_le.mp (hd best)).1
  have h₅ := (abs_le.mp (hn best)).1
  have h₆ := (abs_le.mp (hq best)).1
  linarith

/-- Weighted drift follows from pointwise age-dependent drift. -/
theorem weighted_drift (s : Finset ι) (w age previous : ι → ℝ) (next v : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hnorm : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, |next - previous i| ≤ age i * v) :
    |next - weightedSum s w previous| ≤ weightedSum s w age * v := by
  have heq : next - weightedSum s w previous = ∑ i ∈ s, w i * (next - previous i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul]
    rfl
  rw [heq]
  calc
    _ ≤ ∑ i ∈ s, |w i * (next - previous i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, w i * |next - previous i| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [abs_mul, abs_of_nonneg (hw i hi)]
    _ ≤ ∑ i ∈ s, w i * (age i * v) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = weightedSum s w age * v := by simp [weightedSum, Finset.sum_mul, mul_assoc]

/-- The paper's selection bound on any supplied simultaneous concentration
event. The event itself is a separate probabilistic obligation. -/
theorem selection_from_observations [PseudoMetricSpace Z]
    (s : Finset ι) (w age : ι → ℝ) (z c : ι → Z)
    (loss : Θ → Z → ℝ) (truth : Θ → ℝ) (past : ι → Θ → ℝ)
    (chosen best : Θ) (v noise L ξ : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hnorm : ∑ i ∈ s, w i = 1) (hL : 0 ≤ L)
    (hdrift : ∀ θ i, i ∈ s → |truth θ - past i θ| ≤ age i * v)
    (hnoise : ∀ θ, |weightedSum s w (fun i => past i θ) -
      weightedSum s w (fun i => loss θ (z i))| ≤ noise)
    (hlip : ∀ θ i, i ∈ s → |loss θ (z i) - loss θ (c i)| ≤ L * dist (z i) (c i))
    (hchoice : weightedSum s w (fun i => loss chosen (c i)) ≤
      weightedSum s w (fun i => loss best (c i)) + ξ) :
    truth chosen - truth best ≤
      2 * (weightedSum s w age * v + noise + L * Real.sqrt (distortion s w z c)) + ξ := by
  apply selection_three_errors truth (fun θ => weightedSum s w (fun i => past i θ))
    (fun θ => weightedSum s w (fun i => loss θ (z i)))
    (fun θ => weightedSum s w (fun i => loss θ (c i))) chosen best _ _ _ ξ hchoice
  · intro θ
    exact weighted_drift s w age (fun i => past i θ) (truth θ) v hw hnorm (hdrift θ)
  · exact hnoise
  · intro θ
    exact representative_risk_bound s w z c (loss θ) L hw hnorm hL (hlip θ)

/-- Total-variation control for two normalized mass vectors, using losses in
`[0,1]`. Neither mass vector needs a probabilistic interpretation for this step. -/
theorem normalized_mass_error (s : Finset ι) (p q f : ι → ℝ)
    (hnorm : ∑ i ∈ s, p i = ∑ i ∈ s, q i)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    |weightedSum s p f - weightedSum s q f| ≤
      (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i| := by
  have heq : weightedSum s p f - weightedSum s q f =
      ∑ i ∈ s, (p i - q i) * (f i - 1 / 2) := by
    simp only [weightedSum]
    simp_rw [sub_mul, mul_sub]
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hnorm]
    ring
  rw [heq]
  calc
    _ ≤ ∑ i ∈ s, |(p i - q i) * (f i - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |p i - q i| * (1 / 2 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(hf i hi).1], by linarith [(hf i hi).2]⟩
    _ = (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i| := by rw [← Finset.sum_mul, mul_comm]

/-- Finite-precision risk bound: moving representative locations and encoding
normalized masses incur separate errors. -/
theorem finite_precision_bound [PseudoMetricSpace Z]
    (s : Finset ι) (p q : ι → ℝ) (c c' : ι → Z) (loss : Z → ℝ) (L η : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hpone : ∑ i ∈ s, p i = 1)
    (hqone : ∑ i ∈ s, q i = 1) (hL : 0 ≤ L)
    (hlip : ∀ i ∈ s, |loss (c i) - loss (c' i)| ≤ L * dist (c i) (c' i))
    (hloc : ∀ i ∈ s, dist (c i) (c' i) ≤ η)
    (hloss : ∀ i ∈ s, 0 ≤ loss (c' i) ∧ loss (c' i) ≤ 1) :
    |weightedSum s p (fun i => loss (c i)) - weightedSum s q (fun i => loss (c' i))|
      ≤ L * η + (1 / 2 : ℝ) * ∑ i ∈ s, |p i - q i| := by
  have hmove : |weightedSum s p (fun i => loss (c i)) - weightedSum s p (fun i => loss (c' i))| ≤ L * η := by
    rw [weightedSum, weightedSum, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc
      _ ≤ ∑ i ∈ s, |p i * (loss (c i) - loss (c' i))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, p i * |loss (c i) - loss (c' i)| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul, abs_of_nonneg (hp i hi)]
      _ ≤ ∑ i ∈ s, p i * (L * η) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left ((hlip i hi).trans (mul_le_mul_of_nonneg_left (hloc i hi) hL)) (hp i hi)
      _ = L * η := by rw [← Finset.sum_mul, hpone, one_mul]
  have hm := normalized_mass_error s p q (fun i => loss (c' i)) (hpone.trans hqone.symm) hloss
  have ht := abs_add_le (weightedSum s p (fun i => loss (c i)) - weightedSum s p (fun i => loss (c' i)))
    (weightedSum s p (fun i => loss (c' i)) - weightedSum s q (fun i => loss (c' i)))
  have heq : weightedSum s p (fun i => loss (c i)) - weightedSum s q (fun i => loss (c' i)) =
      (weightedSum s p (fun i => loss (c i)) - weightedSum s p (fun i => loss (c' i))) +
      (weightedSum s p (fun i => loss (c' i)) - weightedSum s q (fun i => loss (c' i))) := by ring
  rw [heq]
  linarith

/-- One-step drift telescopes over a finite number of steps. -/
theorem drift_telescope (risk : ℕ → ℝ) (v : ℝ)
    (hstep : ∀ n, |risk (n + 1) - risk n| ≤ v) (i k : ℕ) :
    |risk (i + k) - risk i| ≤ (k : ℝ) * v := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep (i + k)
    have ht := abs_add_le (risk (i + k + 1) - risk (i + k)) (risk (i + k) - risk i)
    have heq : risk (i + (k + 1)) - risk i =
        (risk (i + k + 1) - risk (i + k)) + (risk (i + k) - risk i) := by
      simp only [Nat.add_assoc]
      ring
    rw [heq]
    push_cast
    linarith

/-- A candidate-independent risk offset cannot change regret. -/
theorem selection_common_shift (truth estimate : Θ → ℝ) (chosen best : Θ) (ξ shift : ℝ)
    (hshift : ∀ θ, truth θ = estimate θ + shift)
    (hchoice : estimate chosen ≤ estimate best + ξ) :
    truth chosen - truth best ≤ ξ := by
  rw [hshift chosen, hshift best]
  linarith

example : weightedSum (Finset.univ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ))
    (fun i => if i = 0 then (1 : ℝ) else 3) = 2 := by
  norm_num [weightedSum, Fin.sum_univ_two]

example (truth estimate : Bool → ℝ)
    (hshift : ∀ θ, truth θ = estimate θ + 100)
    (hchoice : estimate false ≤ estimate true) :
    truth false ≤ truth true := by
  have h := selection_common_shift truth estimate false true 0 100 hshift (by simpa using hchoice)
  linarith

end CausalMemory.Demand
