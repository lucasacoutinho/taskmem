import TaskMemManuscript.AggregateCertificates
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Taylor bounds derived from a Hessian bound along line segments. -/

namespace TaskMemManuscript.TaylorCertificate

open Set Finset
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lagrange's theorem on a unit segment. The second derivative bound is not a
remainder assumption. -/
theorem segment_remainder (g : ℝ → ℝ) (C : ℝ)
    (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (hg0 : DifferentiableAt ℝ g 0)
    (hC : ∀ t ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 g t| ≤ C) :
    |g 1 - g 0 - deriv g 0| ≤ C / 2 := by
  have h := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := g) (n := 1) (x₀ := 0) (x := 1) (by norm_num) (by norm_num; simpa [Set.uIcc_of_le zero_le_one] using hg)
  obtain ⟨t, ht, heq⟩ := h
  have hderiv : derivWithin g (Icc (0 : ℝ) 1) 0 = deriv g 0 := by
    exact hg0.derivWithin (uniqueDiffOn_Icc (by norm_num) 0 (by simp))
  have hp : taylorWithinEval g 1 (uIcc 0 1) 0 1 = g 0 + deriv g 0 := by
    simp [taylorWithinEval_succ, iteratedDerivWithin_one, hderiv]
  rw [hp] at heq
  have hc := hC t (by simpa [Set.uIoo_of_le zero_le_one] using ht)
  norm_num at heq
  rw [show g 1 - g 0 - deriv g 0 = iteratedDeriv 2 g t / 2 by linarith [heq]]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- A bounded operator Hessian yields the second-order Taylor bound on a segment. -/
theorem hessian_remainder (f : E → ℝ) (x v : E) (β : ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • v))
    (hβ : ∀ t ∈ Ioo (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (x + t • v)‖ ≤ β) :
    |f (x + v) - f x - fderiv ℝ f x v| ≤ (β / 2) * ‖v‖^2 := by
  let p : ℝ → E := fun t => x + t • v
  let g : ℝ → ℝ := f ∘ p
  have hp : ContDiff ℝ 2 p := by dsimp [p]; fun_prop
  have hg : ContDiffOn ℝ 2 g (Icc 0 1) := by
    intro t ht
    exact ((hf t ht).comp t hp.contDiffAt).contDiffWithinAt
  have hg0' : DifferentiableAt ℝ g 0 := by
    exact ((hf 0 (by simp)).differentiableAt (by norm_num)).comp 0 (hp.differentiable (by norm_num) 0)
  have hfirst : deriv g 0 = fderiv ℝ f x v := by
    change deriv (fun t : ℝ => f (x + t • v)) 0 = _
    simpa using (DifferentiableAt.deriv_comp_add_smul
      (x := x) (y := v) (t := 0) ((hf 0 (by simp)).differentiableAt (by norm_num)))
  have hpderiv : deriv p = fun _ => v := by
    funext t
    change deriv (fun t : ℝ => x + t • v) t = v
    have hd := ((hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)).deriv
    simpa using hd
  have hpsecond : iteratedDeriv 2 p = fun _ => 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hpderiv]
    simp
  have hsecond : ∀ t ∈ Ioo (0 : ℝ) 1, |iteratedDeriv 2 g t| ≤ β * ‖v‖^2 := by
    intro t ht
    have heq : iteratedDeriv 2 g t = fderiv ℝ (fderiv ℝ f) (x + t • v) v v := by
      rw [show g = f ∘ p from rfl, iteratedDeriv_vcomp_two (hf t ⟨ht.1.le, ht.2.le⟩) hp.contDiffAt]
      simp only [iteratedFDeriv_two_apply, hpderiv, hpsecond,
        ContinuousLinearMap.map_zero, add_zero]
      rfl
    rw [heq, ← Real.norm_eq_abs]
    calc
      ‖fderiv ℝ (fderiv ℝ f) (x + t • v) v v‖ ≤
          ‖fderiv ℝ (fderiv ℝ f) (x + t • v) v‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ f) (x + t • v)‖ * ‖v‖) * ‖v‖ := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ (β * ‖v‖) * ‖v‖ := by gcongr; exact hβ t ht
      _ = β * ‖v‖^2 := by ring
  have hr := segment_remainder g (β * ‖v‖^2) hg hg0' hsecond
  simpa [g, p, hfirst, div_mul_eq_mul_div] using hr

/-- Centered finite groups have aggregate error bounded by squared distortion.
Weights may be normalized to represent the paper's mean. -/
theorem centered_smooth_aggregate {K I : Type*} [Fintype K] [Fintype I]
    (w : K × I → ℝ) (z : K × I → E) (c : K → E) (f : E → ℝ) (β : ℝ)
    (hw : ∀ p, 0 ≤ w p)
    (hcenter : ∀ k, ∑ i, w (k, i) • (z (k, i) - c k) = 0)
    (hf : ∀ p t, t ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ 2 f (c p.1 + t • (z p - c p.1)))
    (hβ : ∀ p t, t ∈ Ioo (0 : ℝ) 1 →
      ‖fderiv ℝ (fderiv ℝ f) (c p.1 + t • (z p - c p.1))‖ ≤ β) :
    |CausalMemory.Demand.weightedSum univ w (fun p => f (z p)) -
      CausalMemory.Demand.weightedSum univ w (fun p => f (c p.1))| ≤
      (β / 2) * CausalMemory.Demand.distortion univ w z (fun p => c p.1) := by
  apply AggregateCertificates.smooth_certificate (B := β / 2)
    (linear := fun p => fderiv ℝ f (c p.1) (z p - c p.1))
    (d2 := fun p => dist (z p) (c p.1)^2)
  · intro p _; exact hw p
  · intro p _
    have h := hessian_remainder f (c p.1) (z p - c p.1) β (hf p) (hβ p)
    simpa [dist_eq_norm] using h
  · dsimp [CausalMemory.Demand.weightedSum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro k hk
    have h := congrArg (fderiv ℝ f (c k)) (hcenter k)
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using h

/-- The weighted mean and its residual identity hold in every real normed space. -/
noncomputable def weightedMean {I : Type*} [Fintype I] (w : I → ℝ) (z : I → E) : E :=
  (∑ i, w i)⁻¹ • ∑ i, w i • z i

theorem weightedMean_centered {I : Type*} [Fintype I] (w : I → ℝ) (z : I → E)
    (h : (∑ i, w i) ≠ 0) :
    ∑ i, w i • (z i - weightedMean w z) = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul]
  simp [weightedMean, smul_smul, h]

/-- A closed bound for finite groups represented by their exact weighted means. -/
theorem mean_smooth_aggregate {K I : Type*} [Fintype K] [Fintype I]
    (w : K × I → ℝ) (z : K × I → E) (f : E → ℝ) (β : ℝ)
    (hw : ∀ p, 0 ≤ w p)
    (hmass : ∀ k, (∑ i, w (k, i)) ≠ 0)
    (hf : ∀ p t, t ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ 2 f (weightedMean (fun i => w (p.1, i)) (fun i => z (p.1, i)) +
        t • (z p - weightedMean (fun i => w (p.1, i)) (fun i => z (p.1, i)))))
    (hβ : ∀ p t, t ∈ Ioo (0 : ℝ) 1 →
      ‖fderiv ℝ (fderiv ℝ f) (weightedMean (fun i => w (p.1, i)) (fun i => z (p.1, i)) +
        t • (z p - weightedMean (fun i => w (p.1, i)) (fun i => z (p.1, i))))‖ ≤ β) :
    |CausalMemory.Demand.weightedSum univ w (fun p => f (z p)) -
      CausalMemory.Demand.weightedSum univ w
        (fun p => f (weightedMean (fun i => w (p.1, i)) (fun i => z (p.1, i))))| ≤
      (β / 2) * CausalMemory.Demand.distortion univ w z
        (fun p => weightedMean (fun i => w (p.1, i)) (fun i => z (p.1, i))) := by
  apply centered_smooth_aggregate w z
    (fun k => weightedMean (fun i => w (k, i)) (fun i => z (k, i))) f β hw
  · intro k
    exact weightedMean_centered _ _ (hmass k)
  · exact hf
  · exact hβ

/-- In finite real Euclidean space the generic distortion is the coordinate
sum of weighted squared residuals. -/
theorem euclidean_distortion_coordinates {I J : Type*} [Fintype I] [Fintype J]
    (w : I → ℝ) (z c : I → EuclideanSpace ℝ J) :
    CausalMemory.Demand.distortion univ w z c =
      ∑ i, w i * (∑ j, (z i j - c i j)^2) := by
  simp only [CausalMemory.Demand.distortion, CausalMemory.Demand.weightedSum,
    EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]

#print axioms euclidean_distortion_coordinates
#print axioms weightedMean_centered
#print axioms mean_smooth_aggregate
#print axioms centered_smooth_aggregate
#print axioms segment_remainder
#print axioms hessian_remainder
end TaskMemManuscript.TaylorCertificate
