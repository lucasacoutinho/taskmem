import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CausalMemory.Evidence

/-- The four equiprobable worlds are the two possible independent fair bits. -/
abbrev World := Bool × Bool

def target (w : World) : Bool := xor w.1 w.2

def first (w : World) : Bool := w.1
def second (w : World) : Bool := w.2
def full (w : World) : World := w
def empty (_ : World) : Unit := ()

/-- Counts under the uniform law; dividing by four gives probabilities. -/
def evidenceCount {A : Type} [DecidableEq A] (view : World → A) (a : A) : ℕ :=
  (Finset.univ.filter fun w : World => view w = a).card

def jointCount {A : Type} [DecidableEq A] (view : World → A) (a : A) (y : Bool) : ℕ :=
  (Finset.univ.filter fun w : World => view w = a ∧ target w = y).card

def posterior {A : Type} [DecidableEq A] (view : World → A) (a : A) (y : Bool) : ℚ :=
  (jointCount view a y : ℚ) / (evidenceCount view a : ℚ)

/-- Zero-one risk is the uniform probability of a prediction error. -/
def errors {A : Type} [DecidableEq A] (view : World → A) (answer : A → Bool) : ℕ :=
  (Finset.univ.filter fun w : World => answer (view w) ≠ target w).card

def risk {A : Type} [DecidableEq A] (view : World → A) (answer : A → Bool) : ℚ :=
  (errors view answer : ℚ) / 4

/-- Joint bit counts establish the uniform independent source law. -/
theorem source_joint_counts : ∀ a b : Bool,
    (Finset.univ.filter fun w : World => first w = a ∧ second w = b).card = 1 := by
  decide

theorem prior_counts : evidenceCount empty () = 4 ∧
    ∀ y, jointCount empty () y = 2 := by
  decide

theorem first_posterior_counts : ∀ a y, evidenceCount first a = 2 ∧ jointCount first a y = 1 := by
  decide

theorem second_posterior_counts : ∀ a y, evidenceCount second a = 2 ∧ jointCount second a y = 1 := by
  decide

theorem individual_posteriors : ∀ a y, posterior first a y = 1 / 2 ∧ posterior second a y = 1 / 2 := by
  intro a y
  have h₁ := first_posterior_counts a y
  have h₂ := second_posterior_counts a y
  simp [posterior, h₁.1, h₁.2, h₂.1, h₂.2]

theorem full_posterior_counts : ∀ w, evidenceCount full w = 1 ∧ jointCount full w (target w) = 1 ∧
    jointCount full w (!target w) = 0 := by
  decide

theorem prior_posterior : ∀ y, posterior empty () y = 1 / 2 := by
  intro y
  have h := prior_counts
  norm_num [posterior, h.1, h.2 y]

theorem full_posteriors : ∀ w, posterior full w (target w) = 1 ∧
    posterior full w (!target w) = 0 := by
  intro w
  have h := full_posterior_counts w
  simp [posterior, h.1, h.2.1, h.2.2]

/-- Conditional error probability for an answer after observing `a`. -/
def posteriorError {A : Type} [DecidableEq A] (view : World → A) (a : A) (answer : Bool) : ℚ :=
  posterior view a (!answer)

theorem individual_conditional_error : ∀ a answer,
    posteriorError first a answer = 1 / 2 ∧ posteriorError second a answer = 1 / 2 := by
  intro a answer
  exact individual_posteriors a (!answer)

theorem full_conditional_error : ∀ w, posteriorError full w (target w) = 0 := by
  intro w
  exact (full_posteriors w).2

theorem no_evidence_errors : ∀ answer : Unit → Bool, errors empty answer = 2 := by
  decide

theorem first_errors : ∀ answer : Bool → Bool, errors first answer = 2 := by
  decide

theorem second_errors : ∀ answer : Bool → Bool, errors second answer = 2 := by
  decide

theorem full_errors : errors full target = 0 := by
  decide

theorem no_evidence_risk : ∀ answer : Unit → Bool, risk empty answer = 1 / 2 := by
  intro answer
  norm_num [risk, no_evidence_errors]

theorem first_risk : ∀ answer : Bool → Bool, risk first answer = 1 / 2 := by
  intro answer
  norm_num [risk, first_errors]

theorem second_risk : ∀ answer : Bool → Bool, risk second answer = 1 / 2 := by
  intro answer
  norm_num [risk, second_errors]

theorem full_risk_zero : risk full target = 0 := by
  simp [risk, full_errors]

theorem no_evidence_bayes_risk :
    (∀ answer, (1 / 2 : ℚ) ≤ risk empty answer) ∧ ∃ answer, risk empty answer = 1 / 2 := by
  exact ⟨fun answer => le_of_eq (no_evidence_risk answer).symm, ⟨fun _ => false, no_evidence_risk _⟩⟩

/-- The infimum is achieved: all single-bit classifiers have risk one half. -/
theorem first_bayes_risk :
    (∀ answer, (1 / 2 : ℚ) ≤ risk first answer) ∧ ∃ answer, risk first answer = 1 / 2 := by
  exact ⟨fun answer => le_of_eq (first_risk answer).symm, ⟨fun _ => false, first_risk _⟩⟩

theorem second_bayes_risk :
    (∀ answer, (1 / 2 : ℚ) ≤ risk second answer) ∧ ∃ answer, risk second answer = 1 / 2 := by
  exact ⟨fun answer => le_of_eq (second_risk answer).symm, ⟨fun _ => false, second_risk _⟩⟩

theorem full_bayes_risk :
    (∀ answer, (0 : ℚ) ≤ risk full answer) ∧ ∃ answer, risk full answer = 0 := by
  constructor
  · intro answer
    unfold risk
    positivity
  · exact ⟨target, full_risk_zero⟩

/-- Greedy compares stopping with a single paid read followed immediately by an
    optimal answer. Both single reads are strictly worse for every positive cost.
    Reading both and then answering has lower total loss for costs below 1/4. -/
theorem greedy_stops_but_pair_improves (c : ℚ) (positive : 0 < c) (cheap : c < 1 / 4) :
    (∀ answer, risk empty (fun _ => false) < c + risk first answer) ∧
    (∀ answer, risk empty (fun _ => false) < c + risk second answer) ∧
    2 * c + risk full target < risk empty (fun _ => false) := by
  constructor
  · intro answer
    rw [no_evidence_risk, first_risk]
    linarith
  constructor
  · intro answer
    rw [no_evidence_risk, second_risk]
    linarith
  · rw [full_risk_zero, no_evidence_risk]
    linarith

end CausalMemory.Evidence
