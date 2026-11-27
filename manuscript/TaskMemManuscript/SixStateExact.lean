import TaskMemManuscript.SixStateMinimum
import Mathlib.Tactic

/-! Exact clockless state count for quarter decay at horizon two.
The five-state contradiction uses actual pair-history representatives and a
kernel-checked enumeration of one unary transition, with no closure premise. -/
namespace TaskMemManuscript.SixStateExact
open CausalMemory.Binary
open TaskMemManuscript.SixStateMinimum

variable {M : Type*}

noncomputable def bit (read : M → ℕ → ℝ) (s : M) (j : ℕ) : Bool :=
  decide ((1/2 : ℝ) < read s j)

/-- A pair of equal bits is recovered by thresholding the readout at that age. -/
lemma bit_pair {encode : List Bool → M} {read : M → ℕ → ℝ}
    (good : Accurate (1/4) (13/32) 2 encode read)
    (h t : List Bool) (b : Bool) (j : ℕ) (hj : j ≤ 2)
    (len : j ≤ h.length) (drop : h.drop j = b :: b :: t) :
    bit read (encode h) j = b := by
  have acc := good h j hj len
  rw [drop] at acc
  have low := value_nonneg (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1) t
  have high := value_le_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1) t
  rcases abs_le.mp acc with ⟨acc1, acc2⟩
  unfold bit
  cases b <;> simp only [value, Bool.false_eq_true, ↓reduceIte] at acc1 acc2
  · apply decide_eq_false
    norm_num at acc1 acc2 ⊢
    linarith
  · apply decide_eq_true
    norm_num at acc1 acc2 ⊢
    linarith

lemma recover {encode : List Bool → M} {read : M → ℕ → ℝ}
    (good : Accurate (1/4) (13/32) 2 encode read)
    (a b : Bool) (t : List Bool) :
    bit read (encode (a :: a :: b :: b :: t)) 0 = a ∧
    bit read (encode (a :: a :: b :: b :: t)) 2 = b := by
  constructor
  · exact bit_pair good _ (b :: b :: t) a 0 (by omega) (by simp) (by simp)
  · exact bit_pair good _ t b 2 (by omega) (by simp) (by simp)

def labels (a b : Bool) : Fin 5 → Bool × Bool :=
  ![(false,false), (true,false), (false,true), (true,true), (a,b)]

def shiftLabel (v : Bool) (p : Bool × Bool) : Bool × Bool := (v, p.1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The transition opposite the repeated label cannot square to the pair shift.
Only the five coordinates of one unary map are enumerated. -/
lemma unary_finite (a b : Bool) (x0 x1 x2 x3 x4 : Fin 5) :
    ¬ ∀ i : Fin 5,
      labels a b ((![x0,x1,x2,x3,x4] : Fin 5 → Fin 5) ((![x0,x1,x2,x3,x4] : Fin 5 → Fin 5) i)) =
        shiftLabel (!a) (labels a b i) := by
  cases a <;> cases b <;> revert x0 x1 x2 x3 x4 <;> decide


noncomputable def stateLabel (read : M → ℕ → ℝ) (s : M) : Bool × Bool :=
  (bit read s 0, bit read s 2)

lemma pair_label {encode : List Bool → M} {read : M → ℕ → ℝ}
    (good : Accurate (1/4) (13/32) 2 encode read) (a b : Bool) (t : List Bool) :
    stateLabel read (encode (a :: a :: b :: b :: t)) = (a,b) := by
  exact Prod.ext (recover good a b t).1 (recover good a b t).2

lemma pair_advance (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate (1/4) (13/32) 2 (List.foldr push initial) read)
    (v a b : Bool) (t : List Bool) :
    stateLabel read (push v (push v ((a :: a :: b :: b :: t).foldr push initial))) =
      shiftLabel v (stateLabel read ((a :: a :: b :: b :: t).foldr push initial)) := by
  rw [pair_label good a b t]
  simpa [shiftLabel] using pair_label good v a (b :: b :: t)

/-- Every accurate finite machine has at least six states. -/
theorem six_states [Fintype M] (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate (1/4) (13/32) 2 (List.foldr push initial) read) :
    6 ≤ Fintype.card M := by
  classical
  by_contra neg
  have small : Fintype.card M ≤ 5 := by omega
  obtain ⟨a,b,c,ha,hb,hc,hd⟩ := five_states_force_extra_pair_history initial push read good small
  let h : Fin 5 → List Bool := ![h00, h10, h01, h11, [a,a,b,b,c,c]]
  let rep : Fin 5 → M := fun i => (h i).foldr push initial
  have labels_rep (i : Fin 5) : stateLabel read (rep i) = labels a b i := by
    fin_cases i <;> simp only [rep, h, labels, h00, h10, h01, h11] <;>
      apply pair_label good
  have hab : rep 0 ≠ rep 1 := by
    intro eq
    have e := congrArg (stateLabel read) eq
    simp [labels_rep, labels] at e
  have hac : rep 0 ≠ rep 2 := by
    intro eq
    have e := congrArg (stateLabel read) eq
    simp [labels_rep, labels] at e
  have had : rep 0 ≠ rep 3 := by
    intro eq
    have e := congrArg (stateLabel read) eq
    simp [labels_rep, labels] at e
  have hbc : rep 1 ≠ rep 2 := by
    intro eq
    have e := congrArg (stateLabel read) eq
    simp [labels_rep, labels] at e
  have hbd : rep 1 ≠ rep 3 := by
    intro eq
    have e := congrArg (stateLabel read) eq
    simp [labels_rep, labels] at e
  have hcd : rep 2 ≠ rep 3 := by
    intro eq
    have e := congrArg (stateLabel read) eq
    simp [labels_rep, labels] at e
  have he0 : rep 4 ≠ rep 0 := by simpa [rep, h] using ha
  have he1 : rep 4 ≠ rep 1 := by simpa [rep, h] using hb
  have he2 : rep 4 ≠ rep 2 := by simpa [rep, h] using hc
  have he3 : rep 4 ≠ rep 3 := by simpa [rep, h] using hd
  have inject : Function.Injective rep := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all
  have card : Fintype.card (Fin 5) = Fintype.card M := by
    have lower := Fintype.card_le_of_injective rep inject
    simp only [Fintype.card_fin] at lower ⊢
    omega
  let e : Fin 5 ≃ M := Equiv.ofBijective rep ((Fintype.bijective_iff_injective_and_card rep).2 ⟨inject, card⟩)
  let f (i : Fin 5) : Fin 5 := e.symm (push (!a) (e i))
  have shift (i : Fin 5) : labels a b (f (f i)) = shiftLabel (!a) (labels a b i) := by
    rw [← labels_rep, ← labels_rep]
    change stateLabel read (rep (e.symm (push (!a) (e (e.symm (push (!a) (e i))))))) = _
    change stateLabel read (e (e.symm (push (!a) (e (e.symm (push (!a) (e i))))))) = _
    simp only [Equiv.apply_symm_apply]
    change stateLabel read (push (!a) (push (!a) (rep i))) = _
    fin_cases i <;> simp only [rep, h, h00, h10, h01, h11] <;>
      apply pair_advance initial push read good
  apply unary_finite a b (f 0) (f 1) (f 2) (f 3) (f 4)
  have fv : (![f 0, f 1, f 2, f 3, f 4] : Fin 5 → Fin 5) = f := by
    funext i
    fin_cases i <;> rfl
  simpa only [fv] using shift

/-- The six-state construction attains the lower bound. -/
theorem six_states_attained :
    ∃ (initial : Fin 6) (push : Bool → Fin 6 → Fin 6) (read : Fin 6 → ℕ → ℝ),
      Accurate (1/4) (13/32) 2 (List.foldr push initial) read := by
  obtain ⟨initial, push, read, good, _⟩ := six_state_witness
  exact ⟨initial, push, read, good⟩

#print axioms unary_finite
#print axioms six_states
#print axioms six_states_attained
end TaskMemManuscript.SixStateExact
