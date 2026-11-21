import CausalMemory.BinaryPacking
import CausalMemory.SparseRegister

/-! The sampling phase costs a bit when a pair of equal events identifies its bit
regardless of the state before the pair. -/
namespace CausalMemory.Binary

theorem Fits.mono {r ε : ℝ} {D n s : ℕ} (h : Fits r ε D n) (hs : n ≤ s) : Fits r ε D s := by
  obtain ⟨initial, push, read, good⟩ := h
  let pad (x : Bits n) : Bits s := fun i => if hi : i.val < n then x ⟨i.val, hi⟩ else false
  let trim (x : Bits s) : Bits n := fun i => x (Fin.castLE hs i)
  have cancel (x : Bits n) : trim (pad x) = x := by funext i; simp [trim, pad, i.isLt]
  let step (b : Bool) (x : Bits s) := pad (push b (trim x))
  have run (h : List Bool) : trim (h.foldr step (pad initial)) = h.foldr push initial := by
    induction h with
    | nil => exact cancel _
    | cons b h ih => simp only [List.foldr_cons, step, cancel, ih]
  refine ⟨pad initial, step, fun x => read (trim x), ?_⟩
  intro h j hj ht
  change |read (trim (h.foldr step (pad initial))) j - value r (h.drop j)| ≤ ε
  rw [run]
  exact good h j hj ht

private def singleBit (n k : ℕ) : Bits n := fun i => decide (i.val = k)

private theorem shift_singleBit (n k : ℕ) :
    shift false (singleBit n k) = singleBit n (k+1) := by
  funext ⟨i, hi⟩
  cases i <;> simp [shift, singleBit]

private theorem shift_fixed {n : ℕ} (x : Bits n) (fixed : shift false x = x) :
    x = fun _ => false := by
  funext ⟨i, hi⟩
  induction i with
  | zero => exact (congrFun fixed ⟨0, hi⟩).symm
  | succ i ih =>
    have prev := congrFun fixed ⟨i+1, hi⟩
    simpa [shift, ← prev] using ih (by omega)

private theorem shift_zero_fiber {m : ℕ} (x : Bits (m+1))
    (vanish : shift false x = fun _ => false) :
    x = (fun _ => false) ∨ x = singleBit (m+1) m := by
  have early (i : ℕ) (hi : i < m) : x ⟨i, by omega⟩ = false := by
    simpa [shift] using congrFun vanish ⟨i+1, by omega⟩
  cases lastBit : x (Fin.last m)
  · left
    funext ⟨i, hi⟩
    by_cases h : i = m
    · subst i; exact lastBit
    · exact early i (by omega)
  · right
    funext ⟨i, hi⟩
    by_cases h : i = m
    · subst i
      change x (Fin.last m) = decide (m = m)
      simpa using lastBit
    · simpa [singleBit, h] using early i (by omega)

/-- A binary register of width at least two has no time-independent transition
whose square is its zero-input shift. -/
theorem zero_shift_has_no_square_root (k : ℕ) (f : Bits (k+2) → Bits (k+2)) :
    ¬ ∀ x, f (f x) = shift false x := by
  intro square
  let z : Bits (k+2) := fun _ => false
  let u := singleBit (k+2) (k+1)
  let v := singleBit (k+2) k
  have shiftZ : shift false z = z := by funext i; simp [shift, z]
  have shiftU : shift false u = z := by
    rw [show u = singleBit (k+2) (k+1) from rfl, shift_singleBit]
    funext i
    simp [singleBit, z, Nat.ne_of_lt i.isLt]
  have shiftV : shift false v = u := shift_singleBit _ _
  have distinct : u ≠ z := by
    intro eq
    simpa [u, z, singleBit] using congrFun eq (Fin.last (k+1))
  have commute (x) : shift false (f x) = f (shift false x) := by rw [← square, ← square x]
  have fixZ : f z = z := shift_fixed _ (by rw [commute, shiftZ])
  have killU : f u = z := by
    rcases shift_zero_fiber (f u) (by rw [commute, shiftU, fixZ]) with h | h
    · exact h
    · change f u = u at h
      have vanish := (square u).trans shiftU
      rw [h] at vanish
      exact vanish
  have vanish (x) (hx : shift false x = z) : f x = z := by
    rcases shift_zero_fiber x hx with h | h
    · simpa only [h] using fixZ
    · simpa only [h] using killU
  have last := vanish (f v) (by rw [commute, shiftV, killU])
  exact distinct (((square v).trans shiftV).symm.trans last)

/-- Thresholding the even-age readouts recovers each bit of a history of pairs.
The strict gap makes the label independent of all inputs before that pair. -/
private theorem label_pairs {M : Type*} {r ε : ℝ} {m : ℕ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (gap : 2*ε < 1-2*r^2)
    {encode : List Bool → M} {read : M → ℕ → ℝ} (good : Accurate r ε (2*m) encode read)
    (h : List Bool) (length : m+1 ≤ h.length) (i : Fin (m+1)) :
    decide (1/2 < read (encode (repeatBlocks 2 h)) (i.val*2)) = register (m+1) h i := by
  have hi : i.val < h.length := lt_of_lt_of_le i.isLt length
  have accurate := good (repeatBlocks 2 h) (i.val*2) (by omega)
    (by rw [length_repeatBlocks]; omega)
  rw [block_query, List.drop_eq_getElem_cons hi] at accurate
  have r2 : r^2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
  have lo := mul_nonneg (sq_nonneg r) (value_nonneg (sq_nonneg r) r2 (h.drop (i.val+1)))
  have up := mul_le_mul_of_nonneg_left (value_le_one (sq_nonneg r) r2 (h.drop (i.val+1)))
    (sq_nonneg r)
  rw [register, List.getElem?_eq_getElem hi, Option.getD_some]
  rcases abs_le.mp accurate with ⟨a,b⟩
  cases bit : h[i.val] with
  | false =>
    simp only [value, bit, Bool.false_eq_true, ↓reduceIte, add_zero] at a b
    apply decide_eq_false
    linarith
  | true =>
    simp only [value, bit, ↓reduceIte] at a b
    apply decide_eq_true
    linarith

private theorem register_ofFn {n : ℕ} (x : Bits n) : register n (List.ofFn x) = x := by
  funext i
  simp only [register, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

/-- Using exactly the public-clock word width forces the effect of two zeros to
be a shift on every state, contradicting the square-root obstruction. -/
theorem phase_bit_necessary {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (gap : 2*ε < 1-2*r^2) (k : ℕ) : ¬ Fits r ε (2*(k+1)) (k+2) := by
  rintro ⟨initial, push, read, good⟩
  let run := List.foldr push initial
  let label (s : Bits (k+2)) : Bits (k+2) := fun i => decide (1/2 < read s (i.val*2))
  let code (x : Bits (k+2)) := run (repeatBlocks 2 (List.ofFn x))
  have recover (h : List Bool) (length : k+2 ≤ h.length) :
      label (run (repeatBlocks 2 h)) = register (k+2) h := by
    funext i
    exact label_pairs hr hr1 gap good h length i
  have leftInv : Function.LeftInverse label code := by
    intro x
    unfold code
    rw [recover _ (by simp)]
    exact register_ofFn x
  have rightInv : Function.RightInverse label code :=
    leftInv.rightInverse_of_surjective (Finite.surjective_of_injective leftInv.injective)
  let f (x) := label (push false (code x))
  apply zero_shift_has_no_square_root k f
  intro x
  change label (push false (code (label (push false (code x))))) = _
  rw [rightInv]
  change label (run (repeatBlocks 2 (false :: List.ofFn x))) = shift false x
  rw [recover _ (by simp)]
  rw [← register_is_causal, List.foldr_cons, register_is_causal, register_ofFn]

/-- At positive even horizons in this error band, storing the phase is optimal. -/
theorem pair_capacity_clockless {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (tolerance : 1-r*(1-r) ≤ 2*ε) (gap : 2*ε < 1-2*r^2) (m s : ℕ) (hm : 0 < m) :
    Fits r ε (2*m) s ↔ m+2 ≤ s := by
  constructor
  · intro fit
    cases m with
    | zero => omega
    | succ k =>
      by_contra h
      exact phase_bit_necessary hr hr1 gap k (fit.mono (by omega))
  · intro budget
    exact (alternate_sample_fits hr hr1 m tolerance).mono budget

theorem six_bits_without_clock (s : ℕ) : Fits (1/4) (13/32) 8 s ↔ 6 ≤ s :=
  pair_capacity_clockless (by norm_num) (by norm_num) (by norm_num) (by norm_num) 4 s (by decide)

end CausalMemory.Binary
