import CausalMemory.Demand
import CausalMemory.Prototypes

/-! Weighted finite certificates. The smooth hypothesis is a pointwise Taylor
remainder estimate, not a theorem deriving that estimate from differentiability. -/

namespace TaskMemManuscript.AggregateCertificates

open Finset
open scoped BigOperators

variable {I : Type*}

/-- Computational rational weighted sum, corresponding to exact rational arithmetic. -/
def rationalWeightedSum (s : Finset I) (w x : I → ℚ) : ℚ :=
  ∑ i ∈ s, w i * x i

/-- Computational rational squared distortion in a finite coordinate space. -/
def rationalDistortion {J : Type*} [Fintype J] (s : Finset I)
    (w : I → ℚ) (z c : I → J → ℚ) : ℚ :=
  rationalWeightedSum s w (fun i => ∑ j, (z i j - c i j)^2)

variable {Z : Type*} [PseudoMetricSpace Z]

/-- The existing generic Lipschitz theorem, explicitly exposed for this package. -/
theorem lipschitz_certificate (s : Finset I) (w : I → ℝ) (z c : I → Z)
    (f : Z → ℝ) (L : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hnorm : ∑ i ∈ s, w i = 1) (hL : 0 ≤ L)
    (hlip : ∀ i ∈ s, |f (z i) - f (c i)| ≤ L * dist (z i) (c i)) :
    |CausalMemory.Demand.weightedSum s w (fun i => f (z i)) -
      CausalMemory.Demand.weightedSum s w (fun i => f (c i))| ≤
      L * Real.sqrt (CausalMemory.Demand.distortion s w z c) :=
  CausalMemory.Demand.representative_risk_bound s w z c f L hw hnorm hL hlip

/-- An exact decomposition and bound for arbitrary representatives. `linear i`
    is the Taylor linear term and `d2 i` the squared distance at observation i. -/
theorem weighted_remainder_certificate (s : Finset I) (w truth estimate linear d2 : I → ℝ)
    (B : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hrem : ∀ i ∈ s, |truth i - estimate i - linear i| ≤ B * d2 i) :
    |CausalMemory.Demand.weightedSum s w truth -
      CausalMemory.Demand.weightedSum s w estimate| ≤
      |CausalMemory.Demand.weightedSum s w linear| +
        B * CausalMemory.Demand.weightedSum s w d2 := by
  let R := CausalMemory.Demand.weightedSum s w (fun i => truth i - estimate i - linear i)
  have ident : CausalMemory.Demand.weightedSum s w truth -
      CausalMemory.Demand.weightedSum s w estimate =
      CausalMemory.Demand.weightedSum s w linear + R := by
    dsimp [R, CausalMemory.Demand.weightedSum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have bound : |R| ≤ B * CausalMemory.Demand.weightedSum s w d2 := by
    dsimp [R, CausalMemory.Demand.weightedSum]
    calc
      |∑ i ∈ s, w i * (truth i - estimate i - linear i)| ≤
          ∑ i ∈ s, |w i * (truth i - estimate i - linear i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, w i * |truth i - estimate i - linear i| := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [abs_mul, abs_of_nonneg (hw i hi)]
      _ ≤ ∑ i ∈ s, w i * (B * d2 i) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrem i hi) (hw i hi)
      _ = B * ∑ i ∈ s, w i * d2 i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  rw [ident]
  exact (abs_add_le _ _).trans (add_le_add_right bound _)

/-- The exact-centroid smooth certificate once weighted linear terms cancel. -/
theorem smooth_certificate (s : Finset I) (w truth estimate linear d2 : I → ℝ)
    (B : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hrem : ∀ i ∈ s, |truth i - estimate i - linear i| ≤ B * d2 i)
    (hcenter : CausalMemory.Demand.weightedSum s w linear = 0) :
    |CausalMemory.Demand.weightedSum s w truth -
      CausalMemory.Demand.weightedSum s w estimate| ≤
        B * CausalMemory.Demand.weightedSum s w d2 := by
  simpa [hcenter] using weighted_remainder_certificate s w truth estimate linear d2 B hw hrem

/-- Affine evaluation has no aggregate error when its weighted linear term cancels. -/
theorem affine_exact (s : Finset I) (w truth estimate linear : I → ℝ)
    (haff : ∀ i ∈ s, truth i - estimate i = linear i)
    (hcenter : CausalMemory.Demand.weightedSum s w linear = 0) :
    CausalMemory.Demand.weightedSum s w truth =
      CausalMemory.Demand.weightedSum s w estimate := by
  have h : CausalMemory.Demand.weightedSum s w truth -
      CausalMemory.Demand.weightedSum s w estimate =
        CausalMemory.Demand.weightedSum s w linear := by
    dsimp [CausalMemory.Demand.weightedSum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_sub, haff i hi]
  linarith

/-- A cluster's Taylor linear aggregate is its gradient dotted with the
    weighted coordinate residual, in any finite coordinate dimension. -/
theorem linear_residual_identity {J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (z : I → J → ℝ) (c g : J → ℝ) :
    (∑ i, w i * (∑ j, g j * (z i j - c j))) =
      ∑ j, g j * (∑ i, w i * (z i j - c j)) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Euclidean Cauchy--Schwarz bounds the linear residual of a cell. -/
theorem euclidean_residual_bound {J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (z : I → J → ℝ) (c g : J → ℝ) :
    |∑ i, w i * (∑ j, g j * (z i j - c j))| ≤
      Real.sqrt (∑ j, (g j)^2) *
        Real.sqrt (∑ j, (∑ i, w i * (z i j - c j))^2) := by
  rw [linear_residual_identity]
  calc
    |∑ j, g j * (∑ i, w i * (z i j - c j))| ≤
        ∑ j, |g j| * |∑ i, w i * (z i j - c j)| := by
      simpa only [abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun j => g j * (∑ i, w i * (z i j - c j))) Finset.univ)
    _ ≤ Real.sqrt (∑ j, (g j)^2) *
          Real.sqrt (∑ j, (∑ i, w i * (z i j - c j))^2) := by
      simpa only [sq_abs] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => |g j|)
          (fun j => |∑ i, w i * (z i j - c j)|)

/-- For an exact weighted mean, every linear Taylor contribution cancels. -/
theorem mean_linear_cancellation {J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (z : I → J → ℝ) (g : J → ℝ)
    (hnonzero : (∑ i, w i) ≠ 0) :
    (∑ i, w i * (∑ j, g j * (z i j - (∑ k, w k * z k j) / (∑ k, w k)))) = 0 := by
  rw [linear_residual_identity]
  simp only [CausalMemory.Prototypes.weighted_centering w _ hnonzero, mul_zero, Finset.sum_const_zero]

/-- The cancellation argument composes over finitely many nonempty weighted cells.
    Each cell may use zero weights for points outside the cell. -/
theorem clustered_mean_linear_cancellation {K J : Type*}
    [Fintype I] [Fintype J] [Fintype K]
    (w : K → I → ℝ) (z : K → I → J → ℝ) (g : K → J → ℝ)
    (hnonzero : ∀ k, (∑ i, w k i) ≠ 0) :
    (∑ k, ∑ i, w k i * (∑ j, g k j *
      (z k i j - (∑ l, w k l * z k l j) / (∑ l, w k l)))) = 0 := by
  simp only [mean_linear_cancellation (w _) (z _) (g _) (hnonzero _), Finset.sum_const_zero]

/-- The exact rational weighted calculation preserves subtraction. -/
theorem rational_weighted_difference (s : Finset I) (w x y : I → ℚ) :
    rationalWeightedSum s w x - rationalWeightedSum s w y =
      rationalWeightedSum s w (fun i => x i - y i) := by
  dsimp [rationalWeightedSum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Embedding the executable rational weighted sum into the real model is exact. -/
theorem rational_weighted_sum_cast (s : Finset I) (w x : I → ℚ) :
    (rationalWeightedSum s w x : ℝ) =
      CausalMemory.Demand.weightedSum s (fun i => (w i : ℝ)) (fun i => (x i : ℝ)) := by
  simp [rationalWeightedSum, CausalMemory.Demand.weightedSum]

/-- Coordinatewise squared distortion embeds exactly from rationals into reals. -/
theorem rational_distortion_cast {J : Type*} [Fintype J]
    (s : Finset I) (w : I → ℚ) (z c : I → J → ℚ) :
    (rationalDistortion s w z c : ℝ) =
      CausalMemory.Demand.weightedSum s (fun i => (w i : ℝ))
        (fun i => ∑ j, ((z i j : ℝ) - (c i j : ℝ))^2) := by
  simp [rationalDistortion, rationalWeightedSum, CausalMemory.Demand.weightedSum]

/-- Exact arithmetic evaluation checks the definitions themselves. -/
example : rationalDistortion (J := Fin 1) (Finset.univ : Finset (Fin 2))
    (fun _ => (1 / 2 : ℚ)) (fun i _ => if i = 0 then 0 else 2)
    (fun _ _ => 1) = 1 := by
  norm_num [rationalDistortion, rationalWeightedSum, Fin.sum_univ_succ]

#print axioms CausalMemory.Demand.representative_mass_identity
#print axioms CausalMemory.Prototypes.weighted_euclidean_raw_moment
#print axioms lipschitz_certificate
#print axioms weighted_remainder_certificate
#print axioms smooth_certificate
#print axioms affine_exact
#print axioms linear_residual_identity
#print axioms euclidean_residual_bound
#print axioms mean_linear_cancellation
#print axioms clustered_mean_linear_cancellation
#print axioms rational_weighted_difference
#print axioms rational_weighted_sum_cast
#print axioms rational_distortion_cast

end TaskMemManuscript.AggregateCertificates
