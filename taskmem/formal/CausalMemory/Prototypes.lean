import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SimpRw

namespace CausalMemory.Prototypes

noncomputable section

/-- Squared Euclidean distance in the plane, in coordinates. -/
def distSq (p q : ℝ × ℝ) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

def euclideanDist (p q : ℝ × ℝ) : ℝ := Real.sqrt (distSq p q)

def query (p : ℝ × ℝ) : ℝ := |p.1|

theorem query_one_lipschitz (p q : ℝ × ℝ) : |query p - query q| ≤ euclideanDist p q := by
  have axis : |p.1 - q.1| ≤ euclideanDist p q := by
    have nonneg : 0 ≤ distSq p q := by unfold distSq; positivity
    have hs := Real.sq_sqrt nonneg
    have hroot := Real.sqrt_nonneg (distSq p q)
    have habs : 0 ≤ |p.1 - q.1| := abs_nonneg _
    have habs_sq : |p.1 - q.1| ^ 2 = (p.1 - q.1) ^ 2 := sq_abs _
    have hysq := sq_nonneg (p.2 - q.2)
    unfold euclideanDist
    unfold distSq at *
    nlinarith
  exact (abs_abs_sub_abs_le_abs_sub p.1 q.1).trans axis

section WeightedMoments

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The exact weighted mean has zero weighted residual. The total must be nonzero;
    no sign restriction on the weights is needed for this algebraic identity. -/
theorem weighted_centering (w z : I → ℝ) (nonzero : (∑ i, w i) ≠ 0) :
    (∑ i, w i * (z i - (∑ k, w k * z k) / (∑ k, w k))) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp
  ring

/-- Exact one-coordinate variance decomposition about an arbitrary representative. -/
theorem weighted_shift (w z : I → ℝ) (center r : ℝ)
    (centered : (∑ i, w i * (z i - center)) = 0) :
    (∑ i, w i * (z i - r)^2) =
      (∑ i, w i * (z i - center)^2) + (∑ i, w i) * (center - r)^2 := by
  calc
    (∑ i, w i * (z i - r)^2) =
        ∑ i, (w i * (z i - center)^2 + (2 * (center - r)) *
          (w i * (z i - center)) + w i * (center - r)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, centered]
      ring

/-- Centered squared distortion expressed in the raw weighted moments. -/
theorem weighted_raw_moment (w z : I → ℝ) (nonzero : (∑ i, w i) ≠ 0) :
    (∑ i, w i * (z i - (∑ k, w k * z k) / (∑ k, w k))^2) =
      (∑ i, w i * (z i)^2) - (∑ i, w i * z i)^2 / (∑ i, w i) := by
  let c := (∑ k, w k * z k) / (∑ k, w k)
  calc
    (∑ i, w i * (z i - c)^2) =
        ∑ i, (w i * (z i)^2 - 2 * c * (w i * z i) + w i * c^2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [c]
      field_simp
      ring

/-- Coordinatewise form of `Q - ‖S‖² / N` for a weighted Euclidean cell. -/
theorem weighted_euclidean_raw_moment (w : I → ℝ) (z : I → J → ℝ)
    (nonzero : (∑ i, w i) ≠ 0) :
    (∑ j, ∑ i, w i * (z i j - (∑ k, w k * z k j) / (∑ k, w k))^2) =
      (∑ j, ∑ i, w i * (z i j)^2) -
        (∑ j, (∑ i, w i * z i j)^2) / (∑ i, w i) := by
  calc
    (∑ j, ∑ i, w i * (z i j - (∑ k, w k * z k j) / (∑ k, w k))^2) =
        ∑ j, ((∑ i, w i * (z i j)^2) - (∑ i, w i * z i j)^2 / (∑ i, w i)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact weighted_raw_moment w (fun i => z i j) nonzero
    _ = _ := by simp only [Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]

/-- Finite-dimensional squared Euclidean distortion decomposes into centered
    distortion plus total weight times squared representative displacement. -/
theorem weighted_euclidean_shift (w : I → ℝ) (z : I → J → ℝ) (r : J → ℝ)
    (nonzero : (∑ i, w i) ≠ 0) :
    (∑ j, ∑ i, w i * (z i j - r j)^2) =
      (∑ j, ∑ i, w i * (z i j - (∑ k, w k * z k j) / (∑ k, w k))^2) +
      (∑ i, w i) * (∑ j, ((∑ k, w k * z k j) / (∑ k, w k) - r j)^2) := by
  calc
    (∑ j, ∑ i, w i * (z i j - r j)^2) =
        ∑ j, ((∑ i, w i * (z i j - (∑ k, w k * z k j) / (∑ k, w k))^2) +
          (∑ i, w i) * ((∑ k, w k * z k j) / (∑ k, w k) - r j)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      exact weighted_shift w (fun i => z i j) _ (r j) (weighted_centering w (fun i => z i j) nonzero)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

end WeightedMoments

namespace Counterexample

def top : ℝ := Real.sqrt (3 / 4)
def bottom : ℝ := -Real.sqrt (399 / 400)

def topLeft : ℝ × ℝ := (-1 / 2, top)
def topRight : ℝ × ℝ := (1 / 2, top)
def bottomLeft : ℝ × ℝ := (-1 / 20, bottom)
def bottomRight : ℝ × ℝ := (1 / 20, bottom)
def topCenter : ℝ × ℝ := (0, top)
def bottomCenter : ℝ × ℝ := (0, bottom)

/-- The four locations represent 1, 1, 50 and 50 equally weighted points. -/
def site : Fin 4 → ℝ × ℝ := ![topLeft, topRight, bottomLeft, bottomRight]
def weight : Fin 4 → ℝ := ![1, 1, 50, 50]
def before : Fin 4 → ℝ × ℝ := ![topCenter, topCenter, bottomLeft, bottomRight]
def after : Fin 4 → ℝ × ℝ := ![topLeft, topRight, bottomCenter, bottomCenter]

def oldCenters : Fin 3 → ℝ × ℝ := ![topCenter, bottomLeft, bottomRight]
def newCenters : Fin 3 → ℝ × ℝ := ![topLeft, topRight, bottomCenter]
def oldGroup : Fin 4 → Fin 3 := ![0, 0, 1, 2]
def newGroup : Fin 4 → Fin 3 := ![0, 1, 2, 2]

def groupMass (group : Fin 4 → Fin 3) (j : Fin 3) : ℝ :=
  ∑ i, if group i = j then weight i else 0

def groupMoment (group : Fin 4 → Fin 3) (j : Fin 3) (coord : (ℝ × ℝ) → ℝ) : ℝ :=
  ∑ i, if group i = j then weight i * coord (site i) else 0

def totalWeight : ℝ := ∑ i, weight i

def distortion (rep : Fin 4 → ℝ × ℝ) : ℝ :=
  (∑ i, weight i * distSq (site i) (rep i)) / totalWeight

def aggregate (rep : Fin 4 → ℝ × ℝ) : ℝ :=
  (∑ i, weight i * query (rep i)) / totalWeight

def trueAggregate : ℝ := aggregate site

def aggregateError (rep : Fin 4 → ℝ × ℝ) : ℝ := |trueAggregate - aggregate rep|

theorem top_sq : top ^ 2 = 3 / 4 := by
  exact Real.sq_sqrt (by norm_num)

theorem bottom_sq : bottom ^ 2 = 399 / 400 := by
  simpa [bottom] using Real.sq_sqrt (show (0 : ℝ) ≤ 399 / 400 by norm_num)

theorem unit_sites (i : Fin 4) : (site i).1 ^ 2 + (site i).2 ^ 2 = 1 := by
  fin_cases i <;> simp [site, topLeft, topRight, bottomLeft, bottomRight] <;>
    nlinarith [top_sq, bottom_sq]

theorem old_representatives (i : Fin 4) : before i = oldCenters (oldGroup i) := by
  fin_cases i <;> rfl

theorem new_representatives (i : Fin 4) : after i = newCenters (newGroup i) := by
  fin_cases i <;> rfl

/-- Both partitions use exactly three nonempty groups. -/
theorem group_masses :
    (∀ j, groupMass oldGroup j = (![2, 50, 50] : Fin 3 → ℝ) j) ∧
    (∀ j, groupMass newGroup j = (![1, 1, 100] : Fin 3 → ℝ) j) := by
  constructor <;> intro j <;> fin_cases j <;>
    norm_num [groupMass, oldGroup, newGroup, weight, Fin.sum_univ_succ]

/-- Each declared representative is the exact weighted mean of its group. -/
theorem exact_group_means :
    (∀ j, groupMoment oldGroup j Prod.fst = groupMass oldGroup j * (oldCenters j).1 ∧
      groupMoment oldGroup j Prod.snd = groupMass oldGroup j * (oldCenters j).2) ∧
    (∀ j, groupMoment newGroup j Prod.fst = groupMass newGroup j * (newCenters j).1 ∧
      groupMoment newGroup j Prod.snd = groupMass newGroup j * (newCenters j).2) := by
  constructor <;> intro j <;> fin_cases j <;>
    norm_num [groupMoment, groupMass, oldGroup, newGroup, oldCenters, newCenters,
      site, weight, topLeft, topRight, bottomLeft, bottomRight, topCenter, bottomCenter,
      Fin.sum_univ_succ] <;> ring

theorem vertical_separation : (1 / 4 : ℝ) ≤ (top - bottom)^2 := by
  have htop : 1 / 2 ≤ top := by
    have h := Real.sqrt_nonneg (3 / 4)
    change 0 ≤ top at h
    nlinarith [top_sq]
  have hbottom : bottom ≤ 0 := by
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)
  have hgap : 1 / 2 ≤ top - bottom := by linarith
  nlinarith [sq_nonneg (top - bottom - 1 / 2)]

/-- Each site's assigned centroid is nearest among the three, before and after. -/
theorem nearest_centroids :
    (∀ i j, distSq (site i) (before i) ≤ distSq (site i) (oldCenters j)) ∧
    (∀ i j, distSq (site i) (after i) ≤ distSq (site i) (newCenters j)) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [distSq, site, before, after, oldCenters, newCenters,
      topLeft, topRight, bottomLeft, bottomRight, topCenter, bottomCenter] <;>
    nlinarith [vertical_separation]

theorem positive_weights (i : Fin 4) : 0 < weight i := by
  fin_cases i <;> norm_num [weight]

theorem total_weight : totalWeight = 102 := by
  norm_num [totalWeight, weight, Fin.sum_univ_succ]

theorem exact_distortions : distortion before = (1 / 2 : ℝ) / 102 ∧
    distortion after = (1 / 4 : ℝ) / 102 := by
  constructor <;>
    norm_num [distortion, totalWeight, site, weight, before, after, distSq,
      topLeft, topRight, bottomLeft, bottomRight, topCenter, bottomCenter, Fin.sum_univ_succ]

theorem exact_aggregates : trueAggregate = 6 / 102 ∧ aggregate before = 5 / 102 ∧
    aggregate after = 1 / 102 := by
  norm_num [trueAggregate, aggregate, totalWeight, site, weight, before, after, query,
    topLeft, topRight, bottomLeft, bottomRight, topCenter, bottomCenter, Fin.sum_univ_succ]

theorem exact_errors : aggregateError before = 1 / 102 ∧ aggregateError after = 5 / 102 := by
  obtain ⟨h0, h1, h2⟩ := exact_aggregates
  unfold aggregateError
  rw [h0, h1, h2]
  norm_num

theorem halved_distortion_fivefold_error : distortion before = 2 * distortion after ∧
    aggregateError after = 5 * aggregateError before ∧ 0 < aggregateError before := by
  obtain ⟨d1, d2⟩ := exact_distortions
  obtain ⟨e1, e2⟩ := exact_errors
  rw [d1, d2, e1, e2]
  norm_num

end Counterexample

end

end CausalMemory.Prototypes
