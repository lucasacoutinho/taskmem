import CausalMemory.Register
import Mathlib.Data.Vector.Basic
import Mathlib.Tactic

/-! A single zero-input transition on `2^n + 1` states whose square
implements the binary zero shift on nonempty, disjoint label fibers. -/
namespace TaskMemManuscript.SingleGeneratorAllWidths

def extra (n : ℕ) : List Bool := List.replicate (n-1) false ++ [true]

/-/
Words are newest-first. Leading zeros precede the newest `true`; the next bit
is the A/B tag, and the remaining bits form the address. For B, flip the tag
to A. For A with height at least three, shift the word and flip its tag to B.
At height two, A moves to the extra copy of the height-one word. `none` is
that extra state, not a failure.
-/ 
def stepList : List Bool → Option (List Bool)
  | [] => some []
  | false :: xs => (stepList xs).map (false :: ·)
  | [true] => some [false]
  | [true, false] => none
  | true :: true :: xs => some (true :: false :: xs)
  | true :: false :: x :: xs => some (false :: true :: true :: (x :: xs).dropLast)

def advance (n : ℕ) : Option (List Bool) → Option (List Bool)
  | none => some (extra n)
  | some xs => stepList xs

def label (n : ℕ) : Option (List Bool) → List Bool
  | none => extra n
  | some xs => xs

def shift (xs : List Bool) : List Bool := false :: xs.dropLast

lemma extra_succ (n : ℕ) (h : 1 ≤ n) : extra (n+1) = false :: extra n := by
  cases n with
  | zero => omega
  | succ n => simp [extra, List.replicate_succ]

lemma step_length (xs ys : List Bool) (h : stepList xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [stepList] at h; subst ys; rfl
  | cons a xs ih =>
    cases a with
    | false =>
      simp only [stepList, Option.map_eq_some_iff] at h
      obtain ⟨z, hz, rfl⟩ := h
      simp [ih z hz]
    | true =>
      cases xs with
      | nil => simp [stepList] at h; subst ys; rfl
      | cons b xs =>
        cases b with
        | true => simp [stepList] at h; subst ys; rfl
        | false =>
          cases xs with
          | nil => simp [stepList] at h
          | cons c xs =>
            simp [stepList] at h
            subst ys
            simp [List.length_dropLast]

lemma step_extra (n : ℕ) (h : 1 ≤ n) : stepList (extra n) = some (List.replicate n false) := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => rfl
    | succ n ih => simpa [extra, List.replicate_succ, stepList] using ih

lemma square_some (xs : List Bool) (h : xs ≠ []) :
    label xs.length (advance xs.length (advance xs.length (some xs))) = shift xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases a with
    | false =>
      cases xs with
      | nil => rfl
      | cons b ys =>
        have hn : 1 ≤ (b :: ys).length := by simp
        have hi := ih (by simp)
        simp only [List.length_cons] at hi ⊢
        simp only [advance, stepList] at hi ⊢
        cases he : stepList (b :: ys) with
        | none =>
          simp [he, label, extra_succ] at hi ⊢
          simpa [shift] using congrArg (List.cons false) hi
        | some z =>
          cases hzstep : stepList z with
          | none =>
            simp [he, hzstep, stepList, label, extra_succ] at hi ⊢
            simpa [shift] using congrArg (List.cons false) hi
          | some v =>
            simp [he, hzstep, stepList, label] at hi ⊢
            simpa [shift] using congrArg (List.cons false) hi
    | true =>
      cases xs with
      | nil => rfl
      | cons b ys =>
        cases b with
        | false =>
          cases ys with
          | nil => rfl
          | cons c zs =>
            simp [advance, label, stepList, shift]
        | true =>
          cases ys with
          | nil => rfl
          | cons c zs =>
            simp [advance, label, stepList, shift]


lemma extra_length (n : ℕ) (h : 1 ≤ n) : (extra n).length = n := by
  simp [extra]
  omega

/-- One state per word, plus an extra copy of the height-one word. -/
abbrev State (n : ℕ) := Option (List.Vector Bool n)

def extraVector (n : ℕ) (h : 1 ≤ n) : List.Vector Bool n := ⟨extra n, extra_length n h⟩

def stateStep {n : ℕ} (hn : 1 ≤ n) : State n → State n
  | none => some (extraVector n hn)
  | some ⟨xs, hx⟩ =>
    match he : stepList xs with
    | none => none
    | some ys => some ⟨ys, by simpa [hx] using step_length xs ys he⟩

def stateLabel {n : ℕ} (hn : 1 ≤ n) (s : State n) : List.Vector Bool n :=
  s.getD (extraVector n hn)

def unpack {n : ℕ} : State n → Option (List Bool)
  | none => none
  | some v => some v.val

lemma unpack_step {n : ℕ} (hn : 1 ≤ n) (s : State n) :
    unpack (stateStep hn s) = advance n (unpack s) := by
  cases s with
  | none => rfl
  | some v =>
    rcases v with ⟨xs, hx⟩
    simp only [stateStep]
    split <;> simp_all [unpack, advance]

lemma unpack_label {n : ℕ} (hn : 1 ≤ n) (s : State n) :
    (stateLabel hn s).val = label n (unpack s) := by
  cases s <;> rfl

lemma square_extra (n : ℕ) (h : 1 ≤ n) :
    label n (advance n (advance n none)) = shift (extra n) := by
  simp only [advance, step_extra n h, label, shift]
  simp only [extra]
  cases n with
  | zero => omega
  | succ n => simp [List.replicate_succ]

lemma state_square_list {n : ℕ} (hn : 1 ≤ n) (s : State n) :
    (stateLabel hn (stateStep hn (stateStep hn s))).val = shift (stateLabel hn s).val := by
  rw [unpack_label, unpack_step, unpack_step, unpack_label]
  cases s with
  | none => exact square_extra n hn
  | some v =>
    rcases v with ⟨xs, hx⟩
    have hxne : xs ≠ [] := by intro he; simp [he] at hx; omega
    simpa [unpack, label, hx] using square_some xs hxne


def bitsLabel {n : ℕ} (hn : 1 ≤ n) (s : State n) : CausalMemory.Binary.Bits n :=
  Equiv.vectorEquivFin Bool n (stateLabel hn s)

lemma list_get_shift {n : ℕ} (v w : List.Vector Bool n) (h : w.val = shift v.val) :
    Equiv.vectorEquivFin Bool n w = CausalMemory.Binary.shift false (Equiv.vectorEquivFin Bool n v) := by
  funext i
  rcases v with ⟨xs, hx⟩
  rcases w with ⟨ys, hy⟩
  change ys = shift xs at h
  rcases i with ⟨j, hj⟩
  cases j with
  | zero =>
    change ys[0]'(by omega) = false
    simp [h, shift]
  | succ j =>
    change ys[j+1]'(by omega) = xs[j]'(by omega)
    simp [h, shift]

lemma bits_square {n : ℕ} (hn : 1 ≤ n) (s : State n) :
    bitsLabel hn (stateStep hn (stateStep hn s)) = CausalMemory.Binary.shift false (bitsLabel hn s) :=
  list_get_shift _ _ (state_square_list hn s)

lemma bits_surjective {n : ℕ} (hn : 1 ≤ n) : Function.Surjective (bitsLabel hn) := by
  intro x
  refine ⟨some ((Equiv.vectorEquivFin Bool n).symm x), ?_⟩
  simp [bitsLabel, stateLabel]

lemma state_card (n : ℕ) : Fintype.card (State n) = 2^n + 1 := by
  rw [Fintype.card_option, Fintype.card_congr (Equiv.vectorEquivFin Bool n)]
  simp


lemma label_some_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (fun v : List.Vector Bool n => bitsLabel hn (some v)) := by
  intro x y h
  exact (Equiv.vectorEquivFin Bool n).injective h

lemma split_label {n : ℕ} (hn : 1 ≤ n) :
    bitsLabel hn none = bitsLabel hn (some (extraVector n hn)) := rfl

/-- The height-one label is the only label with two preimages. -/
lemma split_label_preimage {n : ℕ} (hn : 1 ≤ n) (s : State n) :
    bitsLabel hn s = bitsLabel hn none ↔ s = none ∨ s = some (extraVector n hn) := by
  cases s with
  | none => simp
  | some v =>
    simp only [Option.some_ne_none, false_or]
    constructor
    · intro h
      congr 1
      apply label_some_injective hn
      exact h.trans (split_label hn)
    · intro hv
      have : v = extraVector n hn := Option.some.inj hv
      subst v
      exact (split_label hn).symm

/-- Every label other than the split height-one label has one preimage. -/
theorem other_fibers_singleton {n : ℕ} (hn : 1 ≤ n)
    (x : CausalMemory.Binary.Bits n) (hx : x ≠ bitsLabel hn none) :
    ∃! s, bitsLabel hn s = x := by
  obtain ⟨s, hs⟩ := bits_surjective hn x
  refine ⟨s, hs, ?_⟩
  intro t ht
  cases s with
  | none => exact (hx hs.symm).elim
  | some v =>
    cases t with
    | none => exact (hx ht.symm).elim
    | some w =>
      have heq : w = v := label_some_injective hn (ht.trans hs.symm)
      simp [heq]

/-- Every nonempty width admits a finite single-generator fiber system with
one extra state. The manuscript's range `n ≥ 2` is included. -/
theorem single_generator_barrier (n : ℕ) (hn : 1 ≤ n) :
    ∃ (f : State n → State n) (p : State n → CausalMemory.Binary.Bits n),
      Fintype.card (State n) = 2^n + 1 ∧ Function.Surjective p ∧
      ∀ s, p (f (f s)) = CausalMemory.Binary.shift false (p s) :=
  ⟨stateStep hn, bitsLabel hn, state_card n, bits_surjective hn, bits_square hn⟩

/-- Explicit fibers are the label preimages. -/
theorem single_generator_fibers (n : ℕ) (hn : 1 ≤ n) :
    ∃ (f : State n → State n) (P : CausalMemory.Binary.Bits n → Set (State n)),
      Fintype.card (State n) = 2^n + 1 ∧
      (∀ x, (P x).Nonempty) ∧
      (∀ x y, x ≠ y → Disjoint (P x) (P y)) ∧
      (∀ x s, s ∈ P x → f (f s) ∈ P (CausalMemory.Binary.shift false x)) := by
  refine ⟨stateStep hn, fun x => {s | bitsLabel hn s = x}, state_card n, ?_, ?_, ?_⟩
  · intro x
    exact bits_surjective hn x
  · intro x y hxy
    apply Set.disjoint_left.mpr
    intro s hs ht
    exact hxy (hs.symm.trans ht)
  · intro x s hs
    change bitsLabel hn (stateStep hn (stateStep hn s)) = CausalMemory.Binary.shift false x
    rw [bits_square hn s, hs]

#print axioms single_generator_barrier
#print axioms single_generator_fibers
#print axioms split_label_preimage
#print axioms other_fibers_singleton
end TaskMemManuscript.SingleGeneratorAllWidths
