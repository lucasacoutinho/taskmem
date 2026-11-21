import Bounded
import CausalMemory.Register
import CausalMemory.Similarities
import Mathlib.Tactic.FieldSimp

/-! This overlay requires the paper's mathlib environment. The standalone
executable and its source-addressed build do not import it. -/

namespace TaskMemBounded.PaperRefinement

open CausalMemory.Binary

/-- Interpret a packed natural number as the paper's fixed-width register. -/
def unpack (payload width : Nat) : Bits width :=
  fun i => payload.testBit i.val

/-- The actual packed update implements the paper's newest-first shift. -/
theorem push_refines_shift (payload width : Nat) (bit : Bool) :
    unpack (push payload width bit) width = shift bit (unpack payload width) := by
  funext i
  rcases i with ⟨index, hindex⟩
  cases index with
  | zero =>
    simp [unpack, shift, push_bit_zero payload width bit hindex]
  | succ n =>
    have h : n + 1 < width := by simpa [Nat.succ_eq_add_one] using hindex
    simp [unpack, shift, push_bit_succ payload width n bit h]

/-- The exact rational prefix recurrence denotes the real midpoint in the paper. -/
theorem rationalPrefix_midpoint (p q : Nat) (hpq : p ≤ q) (hq : 0 < q)
    (count : Nat) (bits : Nat → Bool) :
    ((rationalPrefix p q count bits).1 : ℝ) /
        (2 * (rationalPrefix p q count bits).2) =
      midpoint ((p : ℝ) / q) count bits := by
  induction count generalizing bits with
  | zero => norm_num [rationalPrefix, midpoint]
  | succ n ih =>
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
    have ht : ((rationalPrefix p q n (fun i => bits (i + 1))).2 : ℝ) ≠ 0 := by
      rw [rationalPrefix_power]
      exact_mod_cast (pow_ne_zero n (Nat.ne_of_gt hq))
    simp only [midpoint]
    rw [← ih (fun i => bits (i + 1))]
    cases hb : bits 0 <;>
      simp [rationalPrefix, hb, Nat.cast_sub hpq] <;>
      field_simp [hq', ht]

/-- The executable packed rational query equals the real paper decoder at
an arbitrary bit offset; bits beyond the payload are naturally zero. -/
theorem rationalPacked_midpoint (p q count payload offset : Nat)
    (hpq : p ≤ q) (hq : 0 < q) :
    ((rationalPacked p q count (payload >>> offset)).1 : ℝ) /
        (2 * (rationalPacked p q count (payload >>> offset)).2) =
      midpoint ((p : ℝ) / q) count (fun i => payload.testBit (offset + i)) := by
  simp only [rationalPacked_reads_prefix]
  rw [rationalPrefix_midpoint p q hpq hq]
  congr 1
  funext i
  simp [Nat.testBit_shiftRight]

/-- The integer in a persisted payload is the paper's newest-first suffix,
including zero padding at the beginning of a stream. -/
theorem fold_push_register (width : Nat) (h : List Bool) :
    unpack (h.foldr (fun b s => push s width b) 0) width = register width h := by
  rw [← register_is_causal width h]
  induction h with
  | nil => funext i; simp [unpack, register]
  | cons b h ih => simp only [List.foldr_cons, push_refines_shift, ih]

private theorem prefix_agrees (r : ℝ) (k : Nat) {f g : Nat → Bool}
    (h : ∀ i < k, f i = g i) : midpoint r k f = midpoint r k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [midpoint, h 0 (by omega)]
    rw [ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) (fun i hi => h _ (by omega))]

/-- The native full-register computation attains the paper's retrospective
error bound for every input history and every admissible age. -/
theorem packed_retrospective_error (p q width count age : Nat) (h : List Bool)
    (hpq : p ≤ q) (hq : 0 < q) (fits : age + count ≤ width) :
    let payload := h.foldr (fun b s => push s width b) 0
    let result := rationalPacked p q count (payload >>> age)
    |(result.1 : ℝ) / (2 * result.2) - value ((p : ℝ) / q) (h.drop age)| ≤
      ((p : ℝ) / q)^count / 2 := by
  dsimp only
  rw [rationalPacked_midpoint p q count _ age hpq hq]
  have eqBits := fold_push_register width h
  have same := prefix_agrees ((p : ℝ) / q) count
    (f := fun i => (h.foldr (fun b s => push s width b) 0).testBit (age+i))
    (g := fun i => (h.drop age)[i]?.getD false) (by
      intro i hi
      have eqAt := congrFun eqBits ⟨age+i, by omega⟩
      simpa [unpack, register, List.getElem?_drop] using eqAt)
  rw [same]
  exact midpoint_error (by positivity) ((div_le_one (by exact_mod_cast hq)).2 (by exact_mod_cast hpq)) count _

/-- The geometric capacity reported by the implementation counts every short word. -/
theorem wordStates_closed_form (m n : Nat) (hm : 1 < m) :
    wordStates m n = (m ^ (n + 1) - 1) / (m - 1) := by
  have product (j : Nat) : (m - 1) * wordStates m j + 1 = m ^ (j + 1) := by
    induction j with
    | zero => simp [wordStates]; omega
    | succ j ih =>
      rw [pow_succ, ← ih, wordStates]
      have h : m - 1 + 1 = m := by omega
      nlinarith
  have h := product n
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]

private theorem applyHistory_foldr {X : Type*} (F : Nat → X → X) (h : List Nat) (x : X) :
    CausalMemory.Similarities.applyHistory F h x = h.foldr F x := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (F a) ih

/-- On every valid symbol history the native integer update and chronological
decoder attain the paper's metric truncation bound at every admissible age. -/
theorem packed_similarity_error {X : Type*} [PseudoMetricSpace X]
    (F : Nat → X → X) (initial : X) {b R : ℝ} (D k j m : Nat) (h : List Nat)
    (valid : ∀ a ∈ h, a < m) (age : j ≤ D) (elapsed : j ≤ h.length) (b0 : 0 ≤ b)
    (diameter : ∀ x y : X, dist x y ≤ R)
    (upper : ∀ a x y, dist (F a x) (F a y) ≤ b * dist x y) :
    let packed := h.foldr (fun a r => wordPush m (D+k) r a) 0
    let ops := wordRead m (D+k) j k packed
    dist (ops.foldl (fun x a => F a x) initial)
      (CausalMemory.Similarities.state F initial (h.drop j)) ≤ R * b ^ k := by
  dsimp only
  rw [folded_wordPush_rank m (D+k) h valid]
  have bounded : ∀ a ∈ h.take (D+k), a < m := fun a ha => valid a (List.mem_of_mem_take ha)
  rw [wordRead_rank m (D+k) j k _ bounded (List.length_take_le _ _), List.foldl_reverse]
  have result := CausalMemory.Similarities.register_accurate F initial D k b0 diameter upper
    (le_refl _) h j age elapsed
  rw [CausalMemory.Similarities.remember_is_causal] at result
  simpa [CausalMemory.Similarities.registerRead, CausalMemory.Similarities.remember,
    CausalMemory.Similarities.state, applyHistory_foldr] using result

end TaskMemBounded.PaperRefinement
