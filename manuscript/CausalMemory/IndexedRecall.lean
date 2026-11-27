import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Finite deterministic indexed recall under the uniform distribution on bit words. -/

namespace CausalMemory.IndexedRecall

open scoped BigOperators

abbrev Word (n : ℕ) := Fin n → Bool

/-- Number of coordinates on which two bit words disagree. -/
def hamming {n : ℕ} (x y : Word n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => x i ≠ y i).card

/-- Average number of wrong coordinates for the deterministic encoder/decoder. -/
noncomputable def averageDistance {n : ℕ} {M : Type*} (encode : Word n → M)
    (decode : M → Word n) : ℝ :=
  (∑ x : Word n, (hamming x (decode (encode x)) : ℝ)) / (2 : ℝ) ^ n

/-- Probability of an incorrect answer to a uniform coordinate query, for `n > 0`. -/
noncomputable def averageError {n : ℕ} {M : Type*} (encode : Word n → M)
    (decode : M → Word n) : ℝ := averageDistance encode decode / n

/-- Hamming distance is the sum of the individual coordinate error indicators. -/
theorem hamming_eq_error_sum {n : ℕ} (x y : Word n) :
    (hamming x y : ℝ) = ∑ i : Fin n, if x i ≠ y i then 1 else 0 := by
  classical
  simpa [hamming] using
    (Finset.natCast_card_filter (R := ℝ) (fun i : Fin n => x i ≠ y i) Finset.univ)

private theorem hamming_weight {n : ℕ} (z : ℝ) (x y : Word n) :
    z ^ hamming x y = ∏ i : Fin n, if x i ≠ y i then z else 1 := by
  classical
  calc
    z ^ hamming x y = ∏ _i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => x i ≠ y i), z := by
      simp [hamming]
    _ = ∏ i : Fin n, if x i ≠ y i then z else 1 := by rw [Finset.prod_filter]

/-- The exact Hamming-distance generating function, for any reference word. -/
theorem hamming_generating_function {n : ℕ} (z : ℝ) (y : Word n) :
    ∑ x : Word n, z ^ hamming x y = (1 + z) ^ n := by
  classical
  let f (i : Fin n) (b : Bool) : ℝ := if b ≠ y i then z else 1
  have hf : (∑ x : Word n, ∏ i, f i (x i)) = ∏ i, ∑ b, f i b :=
    (Fintype.prod_sum f).symm
  simp_rw [hamming_weight]
  change (∑ x : Word n, ∏ i, f i (x i)) = _
  rw [hf]
  change (∏ i : Fin n, ∑ b : Bool, if b ≠ y i then z else 1) = _
  have hsum (i : Fin n) : (∑ b : Bool, if b ≠ y i then z else 1) = 1 + z := by
    cases y i <;> simp [add_comm]
  simp_rw [hsum]
  simp

private theorem codebook_weight_bound {n : ℕ} {M : Type*} [Fintype M]
    (encode : Word n → M) (decode : M → Word n) {z : ℝ} (hz : 0 ≤ z) :
    (∑ x : Word n, z ^ hamming x (decode (encode x))) ≤
      (Fintype.card M : ℝ) * (1 + z) ^ n := by
  classical
  calc
    _ ≤ ∑ x : Word n, ∑ m : M, z ^ hamming x (decode m) := by
      apply Finset.sum_le_sum
      intro x _
      exact Finset.single_le_sum (f := fun m : M => z ^ hamming x (decode m))
        (fun m _ => pow_nonneg hz _) (Finset.mem_univ (encode x))
    _ = ∑ m : M, ∑ x : Word n, z ^ hamming x (decode m) := Finset.sum_comm
    _ = _ := by simp [hamming_generating_function]

private theorem uniform_geometric_mean {n : ℕ} {M : Type*}
    (encode : Word n → M) (decode : M → Word n) {z : ℝ} (hz : 0 < z) :
    (2 : ℝ) ^ n * z ^ averageDistance encode decode ≤
      ∑ x : Word n, z ^ hamming x (decode (encode x)) := by
  classical
  let N : ℝ := (2 : ℝ) ^ n
  let f : Word n → ℝ := fun x => z ^ hamming x (decode (encode x))
  have hN : 0 < N := by simp [N]
  have hw : (∑ _x : Word n, N⁻¹) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (ne_of_gt hN)
  have hm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Word n => N⁻¹) f (by intro x hx; exact inv_nonneg.mpr hN.le)
    hw (by intro x _; exact pow_nonneg hz.le _)
  have he : (∏ x : Word n, (f x) ^ N⁻¹) = z ^ averageDistance encode decode := by
    have havg : averageDistance encode decode =
        ∑ x : Word n, (hamming x (decode (encode x)) : ℝ) * N⁻¹ := by
      simp [averageDistance, N, Finset.sum_mul, div_eq_mul_inv]
    rw [havg, Real.rpow_sum_of_pos hz]
    apply Finset.prod_congr rfl
    intro x _
    rw [Real.rpow_mul hz.le, Real.rpow_natCast]
  have hright : (∑ x : Word n, N⁻¹ * f x) = (∑ x : Word n, f x) / N := by
    rw [← Finset.mul_sum]
    ring
  rw [he, hright] at hm
  have hb := (le_div_iff₀ hN).mp hm
  simpa [N, f, mul_comm] using hb

/-- A uniform source and a finite codebook obey this generating-function
certificate for every positive `z`. -/
theorem generating_function_bound {n : ℕ} {M : Type*} [Fintype M]
    (encode : Word n → M) (decode : M → Word n) {z : ℝ} (hz : 0 < z) :
    (2 : ℝ) ^ n * z ^ averageDistance encode decode ≤
      (Fintype.card M : ℝ) * (1 + z) ^ n := by
  exact (uniform_geometric_mean encode decode hz).trans (codebook_weight_bound encode decode hz.le)

/-- A bound on mean Hamming error gives a codebook-size certificate. -/
theorem generating_function_error_bound {n : ℕ} {M : Type*} [Fintype M]
    (encode : Word n → M) (decode : M → Word n) {ε z : ℝ}
    (hz : 0 < z) (hz1 : z ≤ 1)
    (error : averageDistance encode decode ≤ (n : ℝ) * ε) :
    (2 : ℝ) ^ n * z ^ ((n : ℝ) * ε) ≤
      (Fintype.card M : ℝ) * (1 + z) ^ n := by
  have hpow := Real.rpow_le_rpow_of_exponent_ge hz hz1 error
  exact (mul_le_mul_of_nonneg_left hpow (pow_nonneg (by norm_num) _)).trans
    (generating_function_bound encode decode hz)

/-- The same bound under a uniform-coordinate error premise. -/
theorem generating_function_average_error_bound {n : ℕ} {M : Type*} [Fintype M]
    (encode : Word n → M) (decode : M → Word n) {ε z : ℝ}
    (hn : 0 < n) (hz : 0 < z) (hz1 : z ≤ 1)
    (error : averageError encode decode ≤ ε) :
    (2 : ℝ) ^ n * z ^ ((n : ℝ) * ε) ≤
      (Fintype.card M : ℝ) * (1 + z) ^ n := by
  apply generating_function_error_bound encode decode hz hz1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (div_le_iff₀ hn').mp error
  simpa [averageError, mul_comm] using h

/-- The generating-function bound at `z = ε / (1 - ε)`, the interior
optimizer for an error threshold at most one half. -/
theorem optimized_error_bound {n : ℕ} {M : Type*} [Fintype M]
    (encode : Word n → M) (decode : M → Word n) {ε : ℝ}
    (hn : 0 < n) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (error : averageError encode decode ≤ ε) :
    (2 : ℝ) ^ n * (ε / (1 - ε)) ^ ((n : ℝ) * ε) ≤
      (Fintype.card M : ℝ) * (1 / (1 - ε)) ^ n := by
  have hden : 0 < 1 - ε := by linarith
  have hz : 0 < ε / (1 - ε) := div_pos hε hden
  have hz1 : ε / (1 - ε) ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have bound := generating_function_average_error_bound encode decode hn hz hz1 error
  have heq : 1 + ε / (1 - ε) = 1 / (1 - ε) := by
    field_simp [ne_of_gt hden]
    ring
  simpa only [heq] using bound

end CausalMemory.IndexedRecall
