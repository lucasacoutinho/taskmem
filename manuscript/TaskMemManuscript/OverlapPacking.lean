import TaskMemManuscript.OverlappingCapacity
import CausalMemory.Register
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log

namespace TaskMemManuscript.OverlapPacking
open CausalMemory.Binary
open TaskMemManuscript.OverlappingCapacity

/-- Every point of the unit interval belongs to a length-n cylinder. -/
theorem cylinder_cover {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1)
    (n : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ w : List Bool, w.length = n ∧ value r w ≤ x ∧ x ≤ value r w + r^n := by
  have hr0 : 0 < r := by linarith
  induction n generalizing x with
  | zero =>
    exact ⟨[], by simp, by simpa [value] using hx0, by simpa [value] using hx1⟩
  | succ n ih =>
    by_cases h : x ≤ r
    · let y := x / r
      have hy0 : 0 ≤ y := div_nonneg hx0 (le_of_lt hr0)
      have hy1 : y ≤ 1 := (div_le_one hr0).2 h
      obtain ⟨w, hw, hlo, hhi⟩ := ih y hy0 hy1
      refine ⟨false :: w, by simp [hw], ?_, ?_⟩
      · simp only [value, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hm := mul_le_mul_of_nonneg_left hlo (le_of_lt hr0)
        dsimp [y] at hm
        have : r * (x / r) = x := by field_simp
        linarith
      · simp only [value, Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ]
        have hm := mul_le_mul_of_nonneg_left hhi (le_of_lt hr0)
        dsimp [y] at hm
        have : r * (x / r) = x := by field_simp
        nlinarith
    · let y := (x - (1-r)) / r
      have hy0 : 0 ≤ y := div_nonneg (by linarith) (le_of_lt hr0)
      have hy1 : y ≤ 1 := (div_le_one hr0).2 (by linarith)
      obtain ⟨w, hw, hlo, hhi⟩ := ih y hy0 hy1
      refine ⟨true :: w, by simp [hw], ?_, ?_⟩
      · simp only [value, ↓reduceIte]
        have hm := mul_le_mul_of_nonneg_left hlo (le_of_lt hr0)
        dsimp [y] at hm
        have : r * ((x-(1-r)) / r) = x-(1-r) := by field_simp
        linarith
      · simp only [value, ↓reduceIte, pow_succ]
        have hm := mul_le_mul_of_nonneg_left hhi (le_of_lt hr0)
        dsimp [y] at hm
        have : r * ((x-(1-r)) / r) = x-(1-r) := by field_simp
        nlinarith

/-- Any integer number of targets whose total tolerance diameter is below one
    can be represented by equally long reachable words, strictly separated. -/
theorem reachable_packing {r ε : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1)
    (he : 0 < ε) (P : ℕ) (hP : ((P-1 : ℕ) : ℝ) * (2*ε) < 1) :
    ∃ n : ℕ, ∃ pre : Fin P → List Bool,
      (∀ i, (pre i).length = n) ∧
      (∀ i j, i ≠ j → 2*ε < |value r (pre i) - value r (pre j)|) := by
  classical
  by_cases hp : P = 0
  · subst P
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hp1 : 1 ≤ P := by omega
  have hden : 0 < (2 * (P : ℝ) + 1) := by positivity
  let δ : ℝ := (1 - ((P-1 : ℕ) : ℝ) * (2*ε)) / (2*(P : ℝ)+1)
  have hd : 0 < δ := div_pos (by linarith) hden
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hd hr1
  have hr0 : 0 < r := by linarith
  have hn0 : 0 < r^n := pow_pos hr0 n
  have hmul : (2*(P : ℝ)+1)*r^n < 1 - ((P-1 : ℕ) : ℝ)*(2*ε) := by
    dsimp [δ] at hn
    have := (lt_div_iff₀ hden).mp hn
    nlinarith
  have hcast : ((P-1 : ℕ) : ℝ) = (P : ℝ)-1 := by
    rw [Nat.cast_sub hp1, Nat.cast_one]
  let y : Fin P → ℝ := fun i => (i.val : ℝ) * (2*ε + 2*r^n)
  have hy (i : Fin P) : 0 ≤ y i ∧ y i ≤ 1 := by
    have hi : (i.val : ℝ) ≤ ((P-1 : ℕ) : ℝ) := by
      exact_mod_cast (show i.val ≤ P-1 by have := i.isLt; omega)
    have hfac : 0 ≤ 2*ε + 2*r^n := by positivity
    have hm := mul_le_mul_of_nonneg_right hi hfac
    constructor
    · dsimp [y]; positivity
    · dsimp [y]; rw [hcast] at hm hmul; nlinarith
  have exists_word (i : Fin P) : ∃ w : List Bool,
      w.length = n ∧ value r w ≤ y i ∧ y i ≤ value r w + r^n :=
    cylinder_cover hr hr1 n (y i) (hy i).1 (hy i).2
  choose pre hlen hlo hhi using exists_word
  refine ⟨n, pre, hlen, ?_⟩
  intro i j hij
  have hne : i.val ≠ j.val := by intro h; apply hij; exact Fin.ext h
  wlog hlt : i.val < j.val generalizing i j
  · have hgt : j.val < i.val := by omega
    have h := this j i hij.symm hne.symm hgt
    rwa [abs_sub_comm] at h
  have hdist : (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
    have : i.val + 1 ≤ j.val := by omega
    have hc : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast this
    linarith
  have hsep : 2*ε < value r (pre j) - value r (pre i) := by
    have hfactor : 0 ≤ 2*ε + 2*r^n := by positivity
    have hm := mul_le_mul_of_nonneg_right hdist hfactor
    dsimp [y] at hlo hhi
    nlinarith [hlo i, hhi j]
  have habs : value r (pre i) - value r (pre j) < 0 := by linarith
  rw [abs_of_neg habs]
  linarith

/-- State lower bound for a deterministic accurate memory, with the clocked
    version as a stronger conclusion. -/
theorem packing_lower_bound_with_clock {M : Type*} [Fintype M] {r ε : ℝ} {D : ℕ}
    (hr : 1 / 2 ≤ r) (hr1 : r < 1) (he : 0 < ε) (P : ℕ)
    (hP : ((P-1 : ℕ) : ℝ)*(2*ε) < 1)
    (gap : D = 0 ∨ 2*ε < 1-r)
    (encode : List Bool → M) (read : M → ℕ → ℕ → ℝ)
    (accuracy : AccurateWithClock r ε D encode read) :
    2^D * P ≤ Fintype.card M := by
  obtain ⟨n, pre, hlen, hsep⟩ := reachable_packing hr hr1 he P hP
  have h := prefix_suffix_packing encode read accuracy pre
    (fun i j => (hlen i).trans (hlen j).symm) hsep gap
  simpa using h

/-- The manuscript constant is exact: strict separation permits the ceiling,
    including when the reciprocal is already an integer. -/
theorem ceil_packing_lower_bound_with_clock {M : Type*} [Fintype M] {r ε : ℝ} {D : ℕ}
    (hr : 1 / 2 ≤ r) (hr1 : r < 1) (he : 0 < ε)
    (gap : D = 0 ∨ 2*ε < 1-r)
    (encode : List Bool → M) (read : M → ℕ → ℕ → ℝ)
    (accuracy : AccurateWithClock r ε D encode read) :
    2^D * ⌈1 / (2*ε)⌉₊ ≤ Fintype.card M := by
  let P := ⌈1 / (2*ε)⌉₊
  have hden : 0 < 2*ε := by positivity
  have hp : 0 < P := by
    dsimp [P]
    exact Nat.ceil_pos.mpr (div_pos zero_lt_one hden)
  have hlt : (P-1 : ℕ) < P := by omega
  have hc : ((P-1 : ℕ) : ℝ) < 1 / (2*ε) := by
    apply Nat.lt_ceil.mp
    exact hlt
  have hP : ((P-1 : ℕ) : ℝ)*(2*ε) < 1 := by
    exact (lt_div_iff₀ hden).mp hc
  exact packing_lower_bound_with_clock hr hr1 he P hP gap encode read accuracy

/-- The same lower bound applies to a clockless deterministic decoder. -/
theorem ceil_packing_lower_bound {M : Type*} [Fintype M] {r ε : ℝ} {D : ℕ}
    (hr : 1 / 2 ≤ r) (hr1 : r < 1) (he : 0 < ε)
    (gap : D = 0 ∨ 2*ε < 1-r)
    (encode : List Bool → M) (read : M → ℕ → ℝ)
    (accuracy : Accurate r ε D encode read) :
    2^D * ⌈1 / (2*ε)⌉₊ ≤ Fintype.card M := by
  apply ceil_packing_lower_bound_with_clock hr hr1 he gap encode (fun m _ j => read m j)
  exact accuracy

/-- The packing lower bound in bits, even for encoders that receive elapsed time. -/
theorem clocked_bits_lower_bound {r ε : ℝ} {D s : ℕ}
    (hr : 1 / 2 ≤ r) (hr1 : r < 1) (he : 0 < ε) (gap : D = 0 ∨ 2*ε < 1-r)
    (encode : List Bool → Bits s) (read : Bits s → ℕ → ℕ → ℝ)
    (accuracy : AccurateWithClock r ε D encode read) :
    D + Nat.clog 2 ⌈1 / (2*ε)⌉₊ ≤ s := by
  let p := ⌈1 / (2*ε)⌉₊
  have hp : 0 < p := Nat.ceil_pos.mpr (by positivity)
  have h : 2^D * p ≤ 2^s := by
    simpa [Bits, p] using ceil_packing_lower_bound_with_clock hr hr1 he gap encode read accuracy
  have hds : D ≤ s := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (le_trans (Nat.le_mul_of_pos_right _ hp) h)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hds
  rw [pow_add] at h
  exact Nat.add_le_add_left (Nat.clog_le_of_le_pow
    (Nat.le_of_mul_le_mul_left h (by positivity))) D

#print axioms clocked_bits_lower_bound
#print axioms cylinder_cover
#print axioms reachable_packing
#print axioms packing_lower_bound_with_clock
#print axioms ceil_packing_lower_bound_with_clock
#print axioms ceil_packing_lower_bound
end TaskMemManuscript.OverlapPacking
