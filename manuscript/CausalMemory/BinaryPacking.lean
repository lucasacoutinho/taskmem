import CausalMemory.Binary
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

namespace CausalMemory.Binary

/-- Accuracy when the decoder is also given the elapsed history length. -/
def AccurateWithClock {M : Type*} (r ε : ℝ) (D : ℕ)
    (encode : List Bool → M) (read : M → ℕ → ℕ → ℝ) : Prop :=
  ∀ h j, j ≤ D → j ≤ h.length →
    |read (encode h) h.length j - value r (h.drop j)| ≤ ε

private theorem value_le_finite {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : List Bool) : value r h ≤ 1 - r ^ h.length := by
  induction h with
  | nil => simp [value]
  | cons b h ih =>
    have hm := mul_le_mul_of_nonneg_left ih hr
    cases b <;> simp [value, pow_succ] at * <;> nlinarith

private theorem value_replicate_true (r : ℝ) (n : ℕ) :
    value r (List.replicate n true) = 1 - r ^ n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    simp only [List.replicate_succ, value, ih, pow_succ, ite_true]
    ring

private theorem value_append_zeros (r : ℝ) (h : List Bool) (n : ℕ) :
    value r (h ++ List.replicate n false) = value r h := by
  have hzero : value r (List.replicate n false) = 0 := by
    induction n with
    | zero => simp [value]
    | succ n ih =>
      rw [List.replicate_succ]
      change r * value r (List.replicate n false) + 0 = 0
      rw [ih]
      ring
  induction h with
  | nil => simpa [value] using hzero
  | cons b h ih => simp only [List.cons_append, value, ih]

private theorem finite_separation {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (h h' : List Bool) (hlen : h.length = h'.length) (hne : h ≠ h') :
    r ^ h.length ≤ |value r h - value r h'| := by
  have hr0 : 0 ≤ r := le_of_lt hr
  have hr1 : r ≤ 1 := by linarith
  induction h generalizing h' with
  | nil =>
    cases h' with
    | nil => exact False.elim (hne rfl)
    | cons b h' => simp at hlen
  | cons b h ih =>
    cases h' with
    | nil => simp at hlen
    | cons b' h' =>
      have hlen' : h.length = h'.length := by simpa using hlen
      have vh0 := value_nonneg hr0 hr1 h
      have vh0' := value_nonneg hr0 hr1 h'
      have vhu := value_le_finite hr0 hr1 h
      have vhu' := value_le_finite hr0 hr1 h'
      rw [← hlen'] at vhu'
      have hvh := mul_le_mul_of_nonneg_left vhu hr0
      have hvh' := mul_le_mul_of_nonneg_left vhu' hr0
      have hp : 0 < r ^ h.length := pow_pos hr _
      have hpr : 0 < r * r ^ h.length := mul_pos hr hp
      cases b <;> cases b' <;> simp only [List.length_cons, value, Bool.false_eq_true,
        ↓reduceIte, add_zero] at *
      · have ht : h ≠ h' := by intro heq; apply hne; simp [heq]
        have hs := ih h' hlen' ht
        have hm := mul_le_mul_of_nonneg_left hs hr0
        have heq : r * value r h - r * value r h' =
            r * (value r h - value r h') := by ring
        rw [heq, abs_mul, abs_of_pos hr, pow_succ]
        nlinarith
      · have hv : r * value r h - (r * value r h' + (1 - r)) < 0 := by
          nlinarith
        rw [abs_of_neg hv, pow_succ]
        nlinarith
      · have hv : 0 < r * value r h + (1 - r) - r * value r h' := by
          nlinarith
        rw [abs_of_pos hv, pow_succ]
        nlinarith
      · have ht : h ≠ h' := by intro heq; apply hne; simp [heq]
        have hs := ih h' hlen' ht
        have hm := mul_le_mul_of_nonneg_left hs hr0
        have heq : r * value r h + (1-r) - (r * value r h' + (1-r)) =
            r * (value r h - value r h') := by ring
        rw [heq, abs_mul, abs_of_pos hr, pow_succ]
        nlinarith

private theorem close_of_same_state {M : Type*} {r ε : ℝ} {D : ℕ}
    {encode : List Bool → M} {read : M → ℕ → ℕ → ℝ}
    (accuracy : AccurateWithClock r ε D encode read) (h h' : List Bool) (j : ℕ)
    (hj : j ≤ D) (hjh : j ≤ h.length) (hjh' : j ≤ h'.length)
    (same_length : h.length = h'.length) (same : encode h = encode h') :
    |value r (h.drop j) - value r (h'.drop j)| ≤ 2 * ε := by
  have h₁ := accuracy h j hj hjh
  have h₂ := accuracy h' j hj hjh'
  rw [same, same_length] at h₁
  rcases abs_le.mp h₁ with ⟨a, b⟩
  rcases abs_le.mp h₂ with ⟨c, d⟩
  apply abs_le.mpr
  constructor <;> linarith

private theorem suffix_eq_of_close {r ε : ℝ} (gap : 2 * ε < 1 - r)
    (w w' p : List Bool) (hlen : w.length = w'.length)
    (close : ∀ j < w.length,
      |value r ((w ++ p).drop j) - value r ((w' ++ p).drop j)| ≤ 2 * ε) : w = w' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => rfl
    | cons b w' => simp at hlen
  | cons b w ih =>
    cases w' with
    | nil => simp at hlen
    | cons b' w' =>
      have hlen' : w.length = w'.length := by simpa using hlen
      have tail_eq : w = w' := by
        apply ih w' hlen'
        intro j hj
        have hc := close (j + 1) (by simp; omega)
        simpa [List.drop_succ_cons] using hc
      subst w'
      have hc := close 0 (by simp)
      simp only [List.cons_append, List.drop_zero, value] at hc
      rcases abs_le.mp hc with ⟨lo, hi⟩
      have hb : b = b' := by
        cases b <;> cases b' <;> simp_all <;> linarith
      simp [hb]

/-- Replace each input by a block of `L` identical events, newest block first. -/
def repeatBlocks (L : ℕ) : List Bool → List Bool
  | [] => []
  | b :: h => List.replicate L b ++ repeatBlocks L h

theorem length_repeatBlocks (L : ℕ) (h : List Bool) :
    (repeatBlocks L h).length = h.length * L := by
  induction h with
  | nil => simp [repeatBlocks]
  | cons b h ih => simp [repeatBlocks, ih, Nat.succ_mul, Nat.add_comm]

private theorem value_block (r : ℝ) (L : ℕ) (b : Bool) (h : List Bool) :
    value r (List.replicate L b ++ h) = r^L * value r h + (if b then 1-r^L else 0) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.replicate_succ, List.cons_append, value, ih, pow_succ]
    cases b <;> simp <;> ring

/-- At block endpoints the stream obeys the original recurrence with decay `r^L`. -/
theorem block_query (r : ℝ) (L : ℕ) (h : List Bool) (j : ℕ) :
    value r ((repeatBlocks L h).drop (j*L)) = value (r^L) (h.drop j) := by
  induction h generalizing j with
  | nil => simp [repeatBlocks, value]
  | cons b h ih =>
    cases j with
    | zero =>
      have tail := ih 0
      simp only [Nat.zero_mul, List.drop_zero] at tail ⊢
      rw [repeatBlocks, value_block, tail, value]
    | succ j =>
      rw [Nat.succ_mul, Nat.add_comm (j*L) L, ← List.drop_drop, repeatBlocks,
        List.drop_left' (List.length_replicate ..), List.drop_succ_cons]
      exact ih j

/-- The `2^(m+1)` equal-length words formed by repeating each bit `L` times
require distinct codes when the first differing block creates a gap above `2*ε`. -/
theorem stride_cardinal_lower_bound_with_clock {M : Type*} [Fintype M] {r ε : ℝ} (L m : ℕ)
    (gap : 2*ε < 1-r^L) (encode : List Bool → M) (read : M → ℕ → ℕ → ℝ)
    (accuracy : AccurateWithClock r ε (m*L) encode read) : 2^(m+1) ≤ Fintype.card M := by
  let history (f : Fin (m+1) → Bool) := repeatBlocks L (List.ofFn f)
  have length_eq (f) : (history f).length = (m+1)*L := by simp [history, length_repeatBlocks]
  have inj : Function.Injective (fun f => encode (history f)) := by
    intro f g same
    apply List.ofFn_injective
    apply suffix_eq_of_close gap _ _ [] (by simp)
    intro j hj
    have bound : j ≤ m := Nat.le_of_lt_succ (by simpa using hj)
    have valid := Nat.mul_le_mul_right L (show j ≤ m+1 by omega)
    have close := close_of_same_state accuracy (history f) (history g) (j*L)
      (Nat.mul_le_mul_right L bound) (by rwa [length_eq]) (by rwa [length_eq])
      ((length_eq f).trans (length_eq g).symm) same
    simpa [history, block_query] using close
  simpa using Fintype.card_le_of_injective _ inj

/-- Even with a free clock, an accurate memory distinguishes all length-`D`
suffixes together with `2^k + 1` well-separated older states. -/
theorem cardinal_lower_bound_with_clock {M : Type*} [Fintype M] {r ε : ℝ} {D k : ℕ}
    (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (gap : D = 0 ∨ 2 * ε < 1 - r) (precision : 2 * ε < r ^ k)
    (encode : List Bool → M) (read : M → ℕ → ℕ → ℝ)
    (accuracy : AccurateWithClock r ε D encode read) :
    2 ^ D * (2 ^ k + 1) ≤ Fintype.card M := by
  classical
  have hr0 : 0 ≤ r := le_of_lt hr
  have hr1 : r ≤ 1 := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < r ^ k - 2 * ε by linarith)
    (show r < 1 by linarith)
  let payload : Option (Fin k → Bool) → List Bool
    | none => List.replicate N true ++ List.replicate (max N k - N) false
    | some f => List.ofFn f ++ List.replicate (max N k - k) false
  have payload_length (p : Option (Fin k → Bool)) : (payload p).length = max N k := by
    cases p <;> simp [payload]
  have distinguish (p q : Option (Fin k → Bool))
      (close : |value r (payload p) - value r (payload q)| ≤ 2 * ε) : p = q := by
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some g =>
        have hg := value_le_finite hr0 hr1 (List.ofFn g)
        simp only [List.length_ofFn] at hg
        have hc : |(1 - r ^ N) - value r (List.ofFn g)| ≤ 2 * ε := by
          simpa [payload, value_append_zeros, value_replicate_true] using close
        have hb := (abs_le.mp hc).2
        linarith
    | some f =>
      cases q with
      | none =>
        have hf := value_le_finite hr0 hr1 (List.ofFn f)
        simp only [List.length_ofFn] at hf
        have hc : |value r (List.ofFn f) - (1 - r ^ N)| ≤ 2 * ε := by
          simpa [payload, value_append_zeros, value_replicate_true] using close
        have hb := (abs_le.mp hc).1
        linarith
      | some g =>
        have hc : |value r (List.ofFn f) - value r (List.ofFn g)| ≤ 2 * ε := by
          simpa [payload, value_append_zeros] using close
        by_contra hneq
        have hfg : f ≠ g := by intro h; apply hneq; rw [h]
        have hlist : List.ofFn f ≠ List.ofFn g := fun h => hfg (List.ofFn_injective h)
        have hs := finite_separation hr hrhalf (List.ofFn f) (List.ofFn g) (by simp) hlist
        simp only [List.length_ofFn] at hs
        linarith
  let history (x : (Fin D → Bool) × Option (Fin k → Bool)) : List Bool :=
    List.ofFn x.1 ++ payload x.2
  have history_len (x : (Fin D → Bool) × Option (Fin k → Bool)) :
      D ≤ (history x).length := by simp [history]
  have history_same_length (x y : (Fin D → Bool) × Option (Fin k → Bool)) :
      (history x).length = (history y).length := by simp [history, payload_length]
  have inject : Function.Injective (fun x => encode (history x)) := by
    intro x y same
    have hc := close_of_same_state accuracy (history x) (history y) D le_rfl
      (history_len x) (history_len y) (history_same_length x y) same
    have second : x.2 = y.2 := by
      apply distinguish
      simpa [history] using hc
    have first : x.1 = y.1 := by
      rcases gap with hzero | hgap
      · subst D
        funext i
        exact Fin.elim0 i
      · apply List.ofFn_injective
        apply suffix_eq_of_close hgap (List.ofFn x.1) (List.ofFn y.1) (payload x.2)
        · simp
        · intro j hj
          have hjD : j < D := by simpa using hj
          have hclose := close_of_same_state accuracy (history x) (history y) j
            (by omega) (by have := history_len x; omega) (by have := history_len y; omega)
            (history_same_length x y) same
          simpa [history, ← second] using hclose
    exact Prod.ext first second
  have bound := Fintype.card_le_of_injective (fun x => encode (history x)) inject
  simpa using bound

/-- The same bound applies when the decoder does not receive a clock. -/
theorem cardinal_lower_bound {M : Type*} [Fintype M] {r ε : ℝ} {D k : ℕ}
    (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (gap : D = 0 ∨ 2 * ε < 1 - r) (precision : 2 * ε < r ^ k)
    (encode : List Bool → M) (read : M → ℕ → ℝ)
    (accuracy : Accurate r ε D encode read) :
    2 ^ D * (2 ^ k + 1) ≤ Fintype.card M := by
  exact cardinal_lower_bound_with_clock hr hrhalf gap precision encode
    (fun m _ j => read m j) (fun h j hj hjh => accuracy h j hj hjh)

/-- The clocked packing contains strictly more than `2^(D+k)` states. -/
theorem cardinal_strict_lower_bound_with_clock {M : Type*} [Fintype M]
    {r ε : ℝ} {D k : ℕ} (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (gap : D = 0 ∨ 2 * ε < 1 - r) (precision : 2 * ε < r ^ k)
    (encode : List Bool → M) (read : M → ℕ → ℕ → ℝ)
    (accuracy : AccurateWithClock r ε D encode read) :
    2 ^ (D + k) < Fintype.card M := by
  have bound := cardinal_lower_bound_with_clock hr hrhalf gap precision encode read accuracy
  have hpos : 0 < (2 : ℕ) ^ D := pow_pos (by decide) _
  rw [pow_add]
  nlinarith

/-- The sharper packing contains strictly more than `2^(D+k)` states. -/
theorem cardinal_strict_lower_bound {M : Type*} [Fintype M] {r ε : ℝ} {D k : ℕ}
    (hr : 0 < r) (hrhalf : r ≤ 1 / 2)
    (gap : D = 0 ∨ 2 * ε < 1 - r) (precision : 2 * ε < r ^ k)
    (encode : List Bool → M) (read : M → ℕ → ℝ)
    (accuracy : Accurate r ε D encode read) :
    2 ^ (D + k) < Fintype.card M := by
  have bound := cardinal_lower_bound hr hrhalf gap precision encode read accuracy
  have hpos : 0 < (2 : ℕ) ^ D := pow_pos (by decide) _
  rw [pow_add]
  nlinarith

end CausalMemory.Binary
