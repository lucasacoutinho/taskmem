import TaskMemManuscript.StationaryLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace TaskMemManuscript.StationaryProductLaw
open MeasureTheory StochasticRecall StationaryLaw
open scoped BigOperators ENNReal

/-- The uniform probability measure on a single Boolean input. -/
noncomputable def fairBit : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance fairBit_probability : IsProbabilityMeasure fairBit := by unfold fairBit; infer_instance

/-- The two-sided iid fair-bit product measure. -/
noncomputable def μ : Measure Path := Measure.infinitePi (fun _ : ℤ => fairBit)
instance product_probability : IsProbabilityMeasure μ := by unfold μ; infer_instance

def index (n f : ℕ) : Fin n ⊕ Fin f → ℤ
  | .inl i => -(i.val : ℤ)
  | .inr j => (j.val : ℤ) + 1

theorem index_injective (n f : ℕ) : Function.Injective (index n f) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [index, neg_inj, Int.natCast_inj] at h
      exact congrArg Sum.inl (Fin.ext h)
    | inr j =>
      simp only [index] at h
      have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
      have hj : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
      omega
  | inr i =>
    cases b with
    | inl j =>
      simp only [index] at h
      have hi : (0 : ℤ) ≤ (i.val : ℤ) := Int.natCast_nonneg _
      have hj : (0 : ℤ) ≤ (j.val : ℤ) := Int.natCast_nonneg _
      omega
    | inr j =>
      simp only [index] at h
      have hij : i.val = j.val := by omega
      exact congrArg Sum.inr (Fin.ext hij)

theorem window_map (n f : ℕ) :
    μ.map (fun x i => x (index n f i)) = Measure.infinitePi (fun _ : Fin n ⊕ Fin f => fairBit) := by
  exact Measure.map_infinitePi_infinitePi_of_inj (index_injective n f)

theorem fairBit_singleton (b : Bool) : fairBit {b} = (2 : ℝ≥0∞)⁻¹ := by
  simp [fairBit, PMF.uniformOfFintype_apply]

theorem finite_product_singleton (n f : ℕ) (w : Fin n ⊕ Fin f → Bool) :
    (Measure.infinitePi (fun _ : Fin n ⊕ Fin f => fairBit)) {w} =
      ((2 : ℝ≥0∞)⁻¹) ^ (n + f) := by
  rw [Measure.infinitePi_singleton_of_fintype]
  simp [fairBit_singleton]

theorem finite_product_integral (n f : ℕ) (h : (Fin n ⊕ Fin f → Bool) → ℝ) :
    (∫ w, h w ∂Measure.infinitePi (fun _ : Fin n ⊕ Fin f => fairBit)) =
      (∑ w, h w) / (2^(n+f) : ℝ) := by
  classical
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, finite_product_singleton, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  rw [← Finset.mul_sum]
  rw [inv_pow]
  ring

/-- Every finite past and future window has the joint uniform law. -/
theorem stationary_uniform : UniformWindows μ := by
  classical
  intro n f g
  let e := Equiv.sumArrowEquivProdArrow (Fin n) (Fin f) Bool
  let h : (Fin n ⊕ Fin f → Bool) → ℝ := fun w => g (e w).1 (e w).2
  have hm : Measurable (fun x : Path => fun i => x (index n f i)) := by fun_prop
  have hh : AEStronglyMeasurable h (Measure.infinitePi (fun _ : Fin n ⊕ Fin f => fairBit)) :=
    (measurable_of_finite h).aestronglyMeasurable
  have hi : (∫ x, g (past n x) (future f x) ∂μ) =
      ∫ w, h w ∂Measure.infinitePi (fun _ : Fin n ⊕ Fin f => fairBit) := by
    rw [← window_map n f]
    rw [integral_map hm.aemeasurable (by rw [window_map n f]; exact hh)]
    rfl
  rw [hi, finite_product_integral]
  congr 1
  calc
    (∑ w, h w) = ∑ p : Word n × Word f, g p.1 p.2 := by
      exact e.sum_comp (fun p => g p.1 p.2)
    _ = ∑ w : Word n, ∑ v : Word f, g w v := by
      rw [Fintype.sum_prod_type]

#print axioms μ
#print axioms product_probability
#print axioms finite_product_integral
#print axioms stationary_uniform
#print axioms fairBit_singleton
#print axioms finite_product_singleton
#print axioms index_injective
#print axioms window_map
end TaskMemManuscript.StationaryProductLaw
