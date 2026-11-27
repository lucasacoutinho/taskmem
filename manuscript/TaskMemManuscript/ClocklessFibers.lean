import CausalMemory.ClocklessCapacity
import Mathlib.Tactic.FinCases

/-! Finite transition witnesses and age-one separation for clockless fibers.
Histories use the `CausalMemory.Binary` newest-first convention. -/
namespace TaskMemManuscript.ClocklessFibers

open CausalMemory.Binary

/-- A concrete five-state system with four two-bit fiber labels. State `4`
shares the label `2`; `advance` is the zero-input transition. -/
def advance (s : Fin 5) : Fin 5 :=
  if s.val = 1 then 4 else if s.val = 3 then 1 else if s.val = 4 then 2 else 0

def label (s : Fin 5) : Bits 2 := fun i =>
  if i.val = 0 then decide (s.val = 1 ∨ s.val = 3)
  else decide (s.val = 2 ∨ s.val = 3 ∨ s.val = 4)

/-- Every two-bit label occurs, including the split label. -/
theorem label_surjective : Function.Surjective label := by
  intro x
  cases h0 : x ⟨0, by omega⟩ <;> cases h1 : x ⟨1, by omega⟩
  case false.false =>
    refine ⟨0, ?_⟩
    funext i
    fin_cases i <;> simp_all [label]
  case false.true =>
    refine ⟨2, ?_⟩
    funext i
    fin_cases i <;> simp_all [label]
  case true.false =>
    refine ⟨1, ?_⟩
    funext i
    fin_cases i <;> simp_all [label]
  case true.true =>
    refine ⟨3, ?_⟩
    funext i
    fin_cases i <;> simp_all [label]

/-- The actual transition, applied twice, implements the zero shift on fibers. -/
theorem advance_twice (s : Fin 5) : label (advance (advance s)) = shift false (label s) := by
  fin_cases s <;> funext i <;> fin_cases i <;> decide

/-- The single-generator barrier is established at `n = 2`: the preimages
of the surjective label are nonempty and pairwise disjoint, and the transition
squares to zero shift on those fibers. -/
theorem single_generator_barrier_n2 :
    ∃ (f : Fin 5 → Fin 5) (p : Fin 5 → Bits 2),
      Function.Surjective p ∧ ∀ s, p (f (f s)) = shift false (p s) :=
  ⟨advance, label, label_surjective, advance_twice⟩

/-- In a five-state system whose first four states are the singleton pair
fibers, the zero step from label `11` must leave those fibers. -/
theorem zero_step_outside_n2 (f : Fin 5 → Fin 5)
    (h0 : f (f 0) = 0) (h1 : f (f 1) = 2)
    (h2 : f (f 2) = 0) (h3 : f (f 3) = 2) : f 3 = 4 := by
  generalize hx : f 3 = x
  fin_cases x <;> simp_all

/-- The corresponding one step from label `00` must leave the fibers. -/
theorem one_step_outside_n2 (f : Fin 5 → Fin 5)
    (h0 : f (f 0) = 1) (h1 : f (f 1) = 3)
    (h2 : f (f 2) = 1) (h3 : f (f 3) = 3) : f 0 = 4 := by
  generalize hx : f 0 = x
  fin_cases x <;> simp_all

/-- Age one distinguishes the two odd-step histories used in the exceptional
`n = 2` outside-state case. No transition or finite-state premise is needed. -/
theorem age_one_separates {M : Type*} {r ε : ℝ} {D : ℕ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (gap : 2 * ε < 1 - 2 * r^2)
    (hD : 1 ≤ D) (encode : List Bool → M) (read : M → ℕ → ℝ)
    (good : Accurate r ε D encode read) (a b : List Bool) :
    encode (false :: true :: true :: a) ≠ encode (true :: false :: false :: b) := by
  intro same
  have hi := good (false :: true :: true :: a) 1 hD (by simp)
  have lo := good (true :: false :: false :: b) 1 hD (by simp)
  rw [same] at hi
  have va0 := value_nonneg hr hr1 a
  have vb1 := value_le_one hr hr1 b
  have ha := mul_nonneg (sq_nonneg r) va0
  have hb := mul_le_mul_of_nonneg_left vb1 (sq_nonneg r)
  simp only [List.drop_succ_cons, List.drop_zero, value,
    ↓reduceIte, Bool.false_eq_true] at hi lo
  rcases abs_le.mp hi with ⟨hi₁, hi₂⟩
  rcases abs_le.mp lo with ⟨lo₁, lo₂⟩
  nlinarith

/-- The exceptional outside-state configuration is incompatible with an
accurate age-one decoder when the extreme labels have pair-history witnesses. -/
theorem outside_n2_incompatible {r ε : ℝ} {D : ℕ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (gap : 2*ε < 1-2*r^2) (hD : 1 ≤ D)
    (initial : Fin 5) (push : Bool → Fin 5 → Fin 5) (read : Fin 5 → ℕ → ℝ)
    (good : Accurate r ε D (List.foldr push initial) read)
    (z0 : push false (push false 0) = 0) (z1 : push false (push false 1) = 2)
    (z2 : push false (push false 2) = 0) (z3 : push false (push false 3) = 2)
    (o0 : push true (push true 0) = 1) (o1 : push true (push true 1) = 3)
    (o2 : push true (push true 2) = 1) (o3 : push true (push true 3) = 3)
    (a b : List Bool)
    (pair11 : (true :: true :: a).foldr push initial = 3)
    (pair00 : (false :: false :: b).foldr push initial = 0) : False := by
  have hz := zero_step_outside_n2 (push false) z0 z1 z2 z3
  have ho := one_step_outside_n2 (push true) o0 o1 o2 o3
  apply age_one_separates hr hr1 gap hD (List.foldr push initial) read good a b
  simpa only [List.foldr_cons, pair11, pair00] using hz.trans ho.symm

/-- Any finite clockless machine in the pair separation band needs at least
one more state than the number of pair labels. This is the existing square-root
obstruction lifted from bit words to an arbitrary finite state type. -/
theorem pair_states_lower_bound {M : Type*} [Fintype M] {r ε : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (gap : 2*ε < 1-2*r^2)
    (k : ℕ) (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate r ε (2*(k+1)) (List.foldr push initial) read) :
    2^(k+2)+1 ≤ Fintype.card M := by
  have gap' : 2*ε < 1-r^2 := by nlinarith [sq_nonneg r]
  have base : 2^(k+2) ≤ Fintype.card M := by
    have clockGood : AccurateWithClock r ε ((k+1)*2) (List.foldr push initial)
        (fun s _ j => read s j) := by
      intro h j hj ht
      apply good h j (by omega) ht
    have bound := stride_cardinal_lower_bound_with_clock 2 (k+1) gap'
      (List.foldr push initial) (fun s _ j => read s j) clockGood
    simpa [Nat.mul_comm] using bound
  by_contra notEnough
  have card : Fintype.card M = Fintype.card (Bits (k+2)) := by
    simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  let e : M ≃ Bits (k+2) := Fintype.equivOfCardEq card
  let step (b : Bool) (s : Bits (k+2)) := e (push b (e.symm s))
  have run (h : List Bool) : h.foldr step (e initial) = e (h.foldr push initial) := by
    induction h with
    | nil => rfl
    | cons b h ih => simp only [List.foldr_cons, ih, step, Equiv.symm_apply_apply]
  apply phase_bit_necessary hr hr1 gap k
  refine ⟨e initial, step, fun s j => read (e.symm s) j, ?_⟩
  intro h j hj ht
  change |read (e.symm (h.foldr step (e initial))) j - value r (h.drop j)| ≤ ε
  rw [run, Equiv.symm_apply_apply]
  exact good h j hj ht

/-- At the manuscript's numerical example this establishes 33 states; the
two-generator theorem in TwoGeneratorCapacity strengthens the lower bound to 34. -/
theorem quarter_pair_states_lower_bound {M : Type*} [Fintype M]
    (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate (1/4) (13/32) 8 (List.foldr push initial) read) :
    33 ≤ Fintype.card M := by
  have bound := pair_states_lower_bound (by norm_num : (0 : ℝ) ≤ 1/4)
    (by norm_num : (1/4 : ℝ) ≤ 1) (by norm_num : 2*(13/32 : ℝ) < 1-2*(1/4 : ℝ)^2)
    3 initial push read good
  norm_num at bound ⊢
  exact bound

#print axioms pair_states_lower_bound
#print axioms quarter_pair_states_lower_bound
#print axioms single_generator_barrier_n2
#print axioms outside_n2_incompatible
#print axioms zero_step_outside_n2
#print axioms one_step_outside_n2
#print axioms label_surjective
#print axioms advance_twice
#print axioms age_one_separates

end TaskMemManuscript.ClocklessFibers
