import TaskMemManuscript.ClocklessFibers
import TaskMemManuscript.SixState
import Mathlib.Tactic

/-! Concrete lower bounds for the quarter-decay, depth-two problem. -/
namespace TaskMemManuscript.SixStateMinimum

open CausalMemory.Binary

variable {M : Type*}

def h00 : List Bool := [false, false, false, false]
def h10 : List Bool := [true, true, false, false]
def h01 : List Bool := [false, false, true, true]
def h11 : List Bool := [true, true, true, true]

theorem separate {encode : List Bool → M} {read : M → ℕ → ℝ}
    (good : Accurate (1/4) (13/32) 2 encode read)
    (a b : List Bool) (j : ℕ) (hj : j ≤ 2) (ha : j ≤ a.length) (hb : j ≤ b.length)
    (gap : (13/16 : ℝ) < |value (1/4) (a.drop j) - value (1/4) (b.drop j)|) :
    encode a ≠ encode b := by
  intro same
  have x := good a j hj ha
  have y := good b j hj hb
  rw [same] at x
  rcases abs_le.mp x with ⟨x₁, x₂⟩
  rcases abs_le.mp y with ⟨y₁, y₂⟩
  -- use the reverse triangle inequality through the two accuracy intervals
  have bound : |value (1/4) (a.drop j) - value (1/4) (b.drop j)| ≤ (13/16 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith
  linarith

theorem five_states {M : Type*} [Fintype M]
    (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate (1/4) (13/32) 2 (List.foldr push initial) read) :
    5 ≤ Fintype.card M := by
  have h := TaskMemManuscript.ClocklessFibers.pair_states_lower_bound
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1)
    (by norm_num : 2*(13/32 : ℝ) < 1-2*(1/4 : ℝ)^2)
    0 initial push read good
  norm_num at h ⊢
  exact h

/-- If the four concrete pair-history representatives are closed under both
pair transitions, accuracy requires two additional distinct states. The closure
hypotheses are substantive and are not implied by accuracy alone in this proof. -/
theorem six_states_of_closed_representatives
    [Fintype M] (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate (1/4) (13/32) 2 (List.foldr push initial) read)
    (z0 : push false (push false (h00.foldr push initial)) = h00.foldr push initial)
    (z1 : push false (push false (h10.foldr push initial)) = h01.foldr push initial)
    (z2 : push false (push false (h01.foldr push initial)) = h00.foldr push initial)
    (z3 : push false (push false (h11.foldr push initial)) = h01.foldr push initial)
    (o0 : push true (push true (h00.foldr push initial)) = h10.foldr push initial)
    (o1 : push true (push true (h10.foldr push initial)) = h11.foldr push initial)
    (o2 : push true (push true (h01.foldr push initial)) = h10.foldr push initial)
    (o3 : push true (push true (h11.foldr push initial)) = h11.foldr push initial) :
    6 ≤ Fintype.card M := by
  let a := h00.foldr push initial
  let b := h10.foldr push initial
  let c := h01.foldr push initial
  let d := h11.foldr push initial
  let x := push false d
  let y := push true a
  have ab : a ≠ b := by
    apply separate good h00 h10 0 (by omega) (by decide) (by decide)
    norm_num [h00, h10, value]
  have ac : a ≠ c := by
    apply separate good h00 h01 2 (by omega) (by decide) (by decide)
    norm_num [h00, h01, value]
  have ad : a ≠ d := by
    apply separate good h00 h11 0 (by omega) (by decide) (by decide)
    norm_num [h00, h11, value]
  have bc : b ≠ c := by
    apply separate good h10 h01 0 (by omega) (by decide) (by decide)
    norm_num [h10, h01, value]
  have bd : b ≠ d := by
    apply separate good h10 h11 2 (by omega) (by decide) (by decide)
    norm_num [h10, h11, value]
  have cd : c ≠ d := by
    apply separate good h01 h11 0 (by omega) (by decide) (by decide)
    norm_num [h01, h11, value]
  change push false (push false a) = a at z0
  change push false (push false b) = c at z1
  change push false (push false c) = a at z2
  change push false (push false d) = c at z3
  change push true (push true a) = b at o0
  change push true (push true b) = d at o1
  change push true (push true c) = b at o2
  change push true (push true d) = d at o3
  have xa : x ≠ a := by dsimp [x]; grind
  have xb : x ≠ b := by dsimp [x]; grind
  have xc : x ≠ c := by dsimp [x]; grind
  have xd : x ≠ d := by dsimp [x]; grind
  have ya : y ≠ a := by dsimp [y]; grind
  have yb : y ≠ b := by dsimp [y]; grind
  have yc : y ≠ c := by dsimp [y]; grind
  have yd : y ≠ d := by dsimp [y]; grind
  have xy : x ≠ y := by
    have sep := TaskMemManuscript.ClocklessFibers.age_one_separates
      (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1)
      (by norm_num : 2*(13/32 : ℝ) < 1-2*(1/4 : ℝ)^2)
      (by omega : 1 ≤ 2) (List.foldr push initial) read good [true, true] [false, false]
    simpa [x, y, d, a, h00, h11, List.foldr_cons] using sep
  let f : Fin 6 → M := ![a,b,c,d,x,y]
  have inject : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [f, Fin.isValue]
  simpa using Fintype.card_le_of_injective f inject

/-- It is enough that the eight length-six pair histories land in the four
length-four representatives. Accuracy identifies the correct representative;
no transition equations or named pair-history witnesses are assumed. -/
theorem six_states_of_pair_image_four [Fintype M]
    (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate (1/4) (13/32) 2 (List.foldr push initial) read)
    (image : ∀ p q r : Bool,
      [p,p,q,q,r,r].foldr push initial = h00.foldr push initial ∨
      [p,p,q,q,r,r].foldr push initial = h10.foldr push initial ∨
      [p,p,q,q,r,r].foldr push initial = h01.foldr push initial ∨
      [p,p,q,q,r,r].foldr push initial = h11.foldr push initial) :
    6 ≤ Fintype.card M := by
  have identify (p q r : Bool) :
      [p,p,q,q,r,r].foldr push initial = [p,p,q,q].foldr push initial := by
    have choices := image p q r
    cases p <;> cases q <;> cases r <;>
      simp only [h00, h10, h01, h11] at choices ⊢ <;>
      rcases choices with h | h | h | h
    all_goals try exact h
    all_goals exfalso
    all_goals first
      | solve
        | apply (separate good _ _ 0 (by omega) (by decide) (by decide) ?_) h
          norm_num [value]
      | solve
        | apply (separate good _ _ 2 (by omega) (by decide) (by decide) ?_) h
          norm_num [value]
  apply six_states_of_closed_representatives initial push read good
  · simpa [h00, h10, h01, h11] using identify false false false
  · simpa [h00, h10, h01, h11] using identify false true false
  · simpa [h00, h10, h01, h11] using identify false false true
  · simpa [h00, h10, h01, h11] using identify false true true
  · simpa [h00, h10, h01, h11] using identify true false false
  · simpa [h00, h10, h01, h11] using identify true true false
  · simpa [h00, h10, h01, h11] using identify true false true
  · simpa [h00, h10, h01, h11] using identify true true true

/-- Any accurate machine with at most five states must have a fifth state
reached by a concrete three-pair history, outside the four representatives. -/
theorem five_states_force_extra_pair_history [Fintype M]
    (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate (1/4) (13/32) 2 (List.foldr push initial) read)
    (small : Fintype.card M ≤ 5) :
    ∃ p q r : Bool,
      [p,p,q,q,r,r].foldr push initial ≠ h00.foldr push initial ∧
      [p,p,q,q,r,r].foldr push initial ≠ h10.foldr push initial ∧
      [p,p,q,q,r,r].foldr push initial ≠ h01.foldr push initial ∧
      [p,p,q,q,r,r].foldr push initial ≠ h11.foldr push initial := by
  classical
  by_contra no_extra
  have image (p q r : Bool) :
      [p,p,q,q,r,r].foldr push initial = h00.foldr push initial ∨
      [p,p,q,q,r,r].foldr push initial = h10.foldr push initial ∨
      [p,p,q,q,r,r].foldr push initial = h01.foldr push initial ∨
      [p,p,q,q,r,r].foldr push initial = h11.foldr push initial := by
    by_contra h
    apply no_extra
    refine ⟨p, q, r, ?_⟩
    push Not at h
    exact h
  have bound := six_states_of_pair_image_four initial push read good image
  omega

/-- The existing six-state construction also satisfies the four-image premise. -/
theorem six_state_witness :
    ∃ (initial : Fin 6) (push : Bool → Fin 6 → Fin 6) (read : Fin 6 → ℕ → ℝ),
      Accurate (1/4) (13/32) 2 (List.foldr push initial) read ∧
      ∀ p q r : Bool,
        [p,p,q,q,r,r].foldr push initial = h00.foldr push initial ∨
        [p,p,q,q,r,r].foldr push initial = h10.foldr push initial ∨
        [p,p,q,q,r,r].foldr push initial = h01.foldr push initial ∨
        [p,p,q,q,r,r].foldr push initial = h11.foldr push initial := by
  let push (b : Bool) (s : Fin 6) := SixState.step s b
  have encode_fold (h : List Bool) : SixState.encode h = h.foldr push 0 := by
    induction h with
    | nil => rfl
    | cons b h ih => simp [SixState.encode, push, ih]
  refine ⟨0, push, fun s j => (SixState.read s j : ℝ), ?_, ?_⟩
  · have feq : SixState.encode = List.foldr push 0 := funext encode_fold
    rw [← feq]
    exact SixState.accurate
  · intro p q r
    cases p <;> cases q <;> cases r <;> decide

#print axioms six_state_witness

#print axioms five_states_force_extra_pair_history

#print axioms six_states_of_pair_image_four

#print axioms five_states
#print axioms six_states_of_closed_representatives

end TaskMemManuscript.SixStateMinimum
