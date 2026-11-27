import TaskMemManuscript.StrideFibers

/-! Arbitrary-width binary specialization of the singleton-fiber stride bound.
The singleton premise is retained explicitly; the results do not cover split fibers. -/
namespace TaskMemManuscript.BinaryStrideCount
open Function CausalMemory.Binary TaskMemManuscript.StrideFibers

def zeroBits (n : ℕ) : Bits n := fun _ => false
def oneBit (n j : ℕ) : Bits n := fun i => decide (i.val = j)

theorem shift_oneBit (n j : ℕ) : shift false (oneBit n j) = oneBit n (j+1) := by
  funext ⟨i, hi⟩
  cases i <;> simp [shift, oneBit]

theorem zero_fixed (n : ℕ) : shift false (zeroBits n) = zeroBits n := by
  funext i; simp [shift, zeroBits]

theorem fixed_zero {n : ℕ} (x : Bits n) (h : shift false x = x) : x = zeroBits n := by
  funext ⟨i, hi⟩
  induction i with
  | zero => exact (congrFun h ⟨0, hi⟩).symm
  | succ i ih =>
    have prev := congrFun h ⟨i+1, hi⟩
    simpa [shift, ← prev, zeroBits] using ih (by omega)

theorem zero_fiber {m : ℕ} (x : Bits (m+1))
    (h : shift false x = zeroBits (m+1)) :
    x = zeroBits (m+1) ∨ x = oneBit (m+1) m := by
  have early (i : ℕ) (hi : i < m) : x ⟨i, by omega⟩ = false := by
    simpa [shift, zeroBits] using congrFun h ⟨i+1, by omega⟩
  cases lastBit : x (Fin.last m)
  · left
    funext ⟨i, hi⟩
    by_cases hi' : i = m
    · subst i; exact lastBit
    · exact early i (by omega)
  · right
    funext ⟨i, hi⟩
    by_cases hi' : i = m
    · subst i; change x (Fin.last m) = _; simpa [oneBit] using lastBit
    · simpa [oneBit, hi'] using early i (by omega)

theorem shift_last (m : ℕ) : shift false (oneBit (m+1) m) = zeroBits (m+1) := by
  rw [shift_oneBit]
  funext i
  simp [oneBit, zeroBits, Nat.ne_of_lt i.isLt]

/-- The second-to-last singleton bit is a height-two witness. -/
theorem height_two (k : ℕ) :
    shift false (oneBit (k+2) k) = oneBit (k+2) (k+1) ∧
    shift false (shift false (oneBit (k+2) k)) = zeroBits (k+2) := by
  constructor
  · exact shift_oneBit _ _
  · rw [shift_oneBit]
    exact shift_last (k+1)

theorem last_ne_zero (m : ℕ) : oneBit (m+1) m ≠ zeroBits (m+1) := by
  intro h
  simpa [oneBit, zeroBits] using congrFun h (Fin.last m)

theorem iterate_shift (n k : ℕ) (x : Bits n) (i : Fin n) :
    ((shift false)^[k]) x i = if h : k ≤ i.val then x ⟨i.val-k, by omega⟩ else false := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply']
    cases i with
    | mk i hi =>
      cases i with
      | zero => simp [shift]
      | succ i =>
        simp only [shift, Nat.succ_ne_zero, Nat.add_sub_cancel]
        rw [ih]
        split <;> split <;> simp_all

/-- Nonzero words whose last bit is zero, hence whose height is at least two. -/
noncomputable def candidates (m : ℕ) : Finset (Bits (m+1)) :=
  Finset.univ.filter (fun x => x (Fin.last m) = false ∧ x ≠ zeroBits (m+1))

theorem candidates_reach (m : ℕ) (x : Bits (m+1)) (hx : x ∈ candidates m) :
    ∃ k, ((shift false)^[k+1]) x = oneBit (m+1) m := by
  classical
  have ⟨hlast, hne⟩ := (Finset.mem_filter.mp hx).2
  have hex : ∃ i : Fin (m+1), x i = true := by
    by_contra h
    apply hne
    funext i
    have : x i ≠ true := fun e => h ⟨i, e⟩
    cases hv : x i <;> simp_all [zeroBits]
  let t : Finset (Fin (m+1)) := Finset.univ.filter (fun i => x i = true)
  have ht : t.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, by simp [t, hi]⟩
  let j := t.min' ht
  have hj : x j = true := (Finset.mem_filter.mp (Finset.min'_mem t ht)).2
  have hjlt : j.val < m := by
    have : j.val ≠ m := by
      intro e
      have : j = Fin.last m := Fin.ext e
      simp_all
    have := j.isLt
    omega
  have hmin (i : Fin (m+1)) (hi : x i = true) : j.val ≤ i.val := by
    have hh : j ≤ i := Finset.min'_le t i (by simp [t, hi])
    exact hh
  refine ⟨m-j.val-1, ?_⟩
  funext i
  rw [iterate_shift]
  by_cases hi : i.val = m
  · have diff : m - (m - j.val - 1 + 1) = j.val := by omega
    simp only [hi, show m-j.val-1+1 ≤ m by omega, ↓reduceDIte, diff, oneBit, decide_true]
    exact hj
  · have ilt : i.val < m := by have := i.isLt; omega
    simp only [oneBit, hi, decide_false]
    split
    next hle =>
      by_cases hv : x ⟨i.val-(m-j.val-1+1), by omega⟩ = true
      · have hm := hmin _ hv
        change j.val ≤ i.val - (m-j.val-1+1) at hm
        omega
      · cases hval : x ⟨i.val-(m-j.val-1+1), by omega⟩ <;> simp_all
    next => rfl

theorem shift_injective_last (m : ℕ) (x y : Bits (m+1))
    (hx : x (Fin.last m) = false) (hy : y (Fin.last m) = false)
    (h : shift false x = shift false y) : x = y := by
  funext ⟨i, hi⟩
  by_cases he : i = m
  · subst i; change x (Fin.last m) = y (Fin.last m); exact hx.trans hy.symm
  · have e := congrFun h ⟨i+1, by omega⟩
    simpa [shift] using e

theorem candidates_image_count (m : ℕ) :
    ((candidates m).image (shift false)).card = 2^m-1 := by
  classical
  have inject : Set.InjOn (shift false) (↑(candidates m) : Set (Bits (m+1))) := by
    intro x hx y hy h
    exact shift_injective_last m x y (Finset.mem_filter.mp hx).2.1
      (Finset.mem_filter.mp hy).2.1 h
  rw [Finset.card_image_iff.mpr inject]
  let f : Bits m → Bits (m+1) := fun x => Fin.snoc x false
  have hf : Injective f := by
    intro a b h
    change (Fin.snoc a false : Bits (m+1)) = Fin.snoc b false at h
    simpa using congrArg Fin.init h
  have seteq : candidates m = (Finset.univ.erase (zeroBits m)).image f := by
    ext x
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase, f]
    constructor
    · rintro ⟨hlast, hne⟩
      refine ⟨Fin.init x, ⟨?_, trivial⟩, ?_⟩
      · intro h
        apply hne
        rw [← Fin.snoc_init_self x, h, hlast]
        funext i
        simp [Fin.snoc, zeroBits]
      · simpa [hlast] using Fin.snoc_init_self x
    · rintro ⟨y, ⟨hne, _⟩, rfl⟩
      constructor
      · simp
      · intro h
        apply hne
        have h' := congrArg Fin.init h
        have hz : Fin.init (zeroBits (m+1)) = zeroBits m := by
          funext i; rfl
        simpa [hz] using h'
  rw [seteq, Finset.card_image_of_injective _ hf, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Bits, Fintype.card_bool]

theorem shift_snoc_init (m : ℕ) (x : Bits (m+1)) :
    shift false (Fin.snoc (Fin.init x) false) = shift false x := by
  funext ⟨i, hi⟩
  cases i with
  | zero => simp [shift]
  | succ i =>
    simp only [shift, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have : i < m := by omega
    change Fin.snoc (Fin.init x) false (Fin.castSucc ⟨i, this⟩) = x (Fin.castSucc ⟨i, this⟩)
    rw [Fin.snoc_castSucc]
    rfl

theorem candidate_image_eq_nonzero_parents (m : ℕ) :
    (candidates m).image (shift false) =
      (Finset.univ.image (shift false : Bits (m+1) → Bits (m+1))).erase (zeroBits (m+1)) := by
  classical
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ⟨x, rfl⟩⟩
    intro hz
    have hf := zero_fiber x hz
    rcases hf with h | h
    · exact (Finset.mem_filter.mp hx).2.2 h
    · have last := (Finset.mem_filter.mp hx).2.1
      rw [h] at last
      simp [oneBit] at last
  · rintro ⟨hne, x, rfl⟩
    let x' : Bits (m+1) := Fin.snoc (Fin.init x) false
    have hs : shift false x' = shift false x := shift_snoc_init m x
    refine ⟨x', ?_, hs⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · simp [x']
    · intro hz
      apply hne
      rw [← hs, hz, zero_fixed]

/-- The image of zero shift contains exactly this many nonzero words. -/
theorem nonzero_parents_count (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.univ.image (shift false : Bits n → Bits n)).erase (zeroBits n)).card =
      2^(n-1)-1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← candidate_image_eq_nonzero_parents, candidates_image_count]
  simp

/-- General stride bound, conditional on an injective singleton embedding. -/
theorem binary_stride_lower {M : Type*} [Fintype M]
    (n : ℕ) (hn : 2 ≤ n) (e : Bits n → M) (F : M → M)
    (inj : Injective e) (L : ℕ) (hL : 2 ≤ L)
    (block : ∀ x, (F^[L]) (e x) = e (shift false x)) :
    2^n + (L-1)*(2^(n-1)-1) ≤ Fintype.card M := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := stride_orbit_cardinal (shift false) e F inj L hL block
    (zeroBits (m+1)) (oneBit (m+1) m) (zero_fixed _) (shift_last m)
    (last_ne_zero m) (fixed_zero) (zero_fiber) (candidates m) (candidates_reach m)
  simpa [Bits, Fintype.card_bool, candidates_image_count] using h

/-- The stride-two specialization. -/
theorem binary_square_lower {M : Type*} [Fintype M]
    (n : ℕ) (hn : 2 ≤ n) (e : Bits n → M) (F : M → M)
    (inj : Injective e) (square : ∀ x, F (F (e x)) = e (shift false x)) :
    2^n + (2^(n-1)-1) ≤ Fintype.card M := by
  have h := binary_stride_lower n hn e F inj 2 (by omega) (by
    intro x
    simpa [Function.iterate_succ_apply] using square x)
  simpa using h

/-- Accurate block endpoint readouts recover every bit of a sufficiently long block history. -/
theorem accurate_block_label {M : Type*} {r ε : ℝ} (n L : ℕ) (hn : 1 ≤ n)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (gap : 2*ε < 1-2*r^L)
    (encode : List Bool → M) (read : M → ℕ → ℝ)
    (good : Accurate r ε ((n-1)*L) encode read)
    (h : List Bool) (hlen : n ≤ h.length) (i : Fin n) :
    decide (1/2 < read (encode (repeatBlocks L h)) (i.val*L)) = register n h i := by
  have hi : i.val < h.length := lt_of_lt_of_le i.isLt hlen
  have accurate := good (repeatBlocks L h) (i.val*L)
    (Nat.mul_le_mul_right L (by omega : i.val ≤ n-1))
    (by rw [length_repeatBlocks]; exact Nat.mul_le_mul_right L (by omega))
  rw [block_query, List.drop_eq_getElem_cons hi] at accurate
  have rp0 : 0 ≤ r^L := pow_nonneg hr _
  have rp1 : r^L ≤ 1 := pow_le_one₀ hr hr1
  have lo := mul_nonneg rp0 (value_nonneg rp0 rp1 (h.drop (i.val+1)))
  have up := mul_le_mul_of_nonneg_left (value_le_one rp0 rp1 (h.drop (i.val+1))) rp0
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

/-- Accurate recursive block histories give the embedding when each block label
has a single state across all sufficiently long block histories. -/
theorem accurate_singleton_embedding {M : Type*} {r ε : ℝ}
    (n L : ℕ) (hn : 2 ≤ n) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (gap : 2*ε < 1-2*r^L) (initial : M) (push : Bool → M → M)
    (read : M → ℕ → ℝ)
    (good : Accurate r ε ((n-1)*L) (List.foldr push initial) read)
    (singleton : ∀ h h' : List Bool, n ≤ h.length → n ≤ h'.length →
      register n h = register n h' →
      (repeatBlocks L h).foldr push initial = (repeatBlocks L h').foldr push initial) :
    ∃ e : Bits n → M, Injective e ∧
      ∀ x, ((push false)^[L]) (e x) = e (shift false x) := by
  let e (x : Bits n) : M := (repeatBlocks L (List.ofFn x)).foldr push initial
  let label (s : M) : Bits n := fun i => decide (1/2 < read s (i.val*L))
  have reg (x : Bits n) : register n (List.ofFn x) = x := by
    funext i
    simp only [register, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  have recover (h : List Bool) (len : n ≤ h.length) :
      label ((repeatBlocks L h).foldr push initial) = register n h := by
    funext i
    exact accurate_block_label n L (by omega) hr hr1 gap _ read good h len i
  have inj : Injective e := by
    intro x y h
    have hx : label (e x) = x := by simpa [e, reg] using recover (List.ofFn x) (by simp)
    have hy : label (e y) = y := by simpa [e, reg] using recover (List.ofFn y) (by simp)
    exact hx.symm.trans ((congrArg label h).trans hy)
  have iter (k : ℕ) (s : M) :
      (List.replicate k false).foldr push s = ((push false)^[k]) s := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih, Function.iterate_succ_apply']
  have block (x : Bits n) : ((push false)^[L]) (e x) = e (shift false x) := by
    have hs : register n (false :: List.ofFn x) = shift false x := by
      calc
        register n (false :: List.ofFn x) =
            (false :: List.ofFn x).foldr shift (register n []) := (register_is_causal _ _).symm
        _ = shift false (register n (List.ofFn x)) := by rw [List.foldr_cons, register_is_causal]
        _ = shift false x := by rw [reg]
    have he := singleton (false :: List.ofFn x) (List.ofFn (shift false x))
      (by simp) (by simp) (by rw [hs, reg])
    change (repeatBlocks L (false :: List.ofFn x)).foldr push initial = _ at he
    rw [repeatBlocks, List.foldr_append, iter] at he
    exact he
  exact ⟨e, inj, block⟩

/-- The singleton assumption plus accurate recursive block histories implies
the general-stride state bound. -/
theorem accurate_singleton_stride_lower {M : Type*} [Fintype M] {r ε : ℝ}
    (n L : ℕ) (hn : 2 ≤ n) (hL : 2 ≤ L) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (gap : 2*ε < 1-2*r^L) (initial : M) (push : Bool → M → M)
    (read : M → ℕ → ℝ)
    (good : Accurate r ε ((n-1)*L) (List.foldr push initial) read)
    (singleton : ∀ h h' : List Bool, n ≤ h.length → n ≤ h'.length →
      register n h = register n h' →
      (repeatBlocks L h).foldr push initial = (repeatBlocks L h').foldr push initial) :
    2^n + (L-1)*(2^(n-1)-1) ≤ Fintype.card M := by
  obtain ⟨e, inj, block⟩ :=
    accurate_singleton_embedding n L hn hr hr1 gap initial push read good singleton
  exact binary_stride_lower n hn e (push false) inj L hL block

#print axioms nonzero_parents_count
#print axioms candidates_reach
#print axioms binary_stride_lower
#print axioms binary_square_lower
#print axioms accurate_singleton_embedding
#print axioms accurate_singleton_stride_lower
end TaskMemManuscript.BinaryStrideCount
