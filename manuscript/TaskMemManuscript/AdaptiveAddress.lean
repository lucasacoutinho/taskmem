import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace TaskMemManuscript.AdaptiveAddress

/-- A reader gets precisely the pointer and then the addressed bit. -/
def adaptiveTranscript {n : ℕ} (pointer : Fin n) (payload : Fin n → Bool) : Fin n × Bool :=
  (pointer, payload pointer)

def adaptiveAnswer {n : ℕ} (transcript : Fin n × Bool) : Bool := transcript.2

theorem adaptive_reads_addressed_bit {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    adaptiveAnswer (adaptiveTranscript i x) = x i := rfl

/-- Error probability after a bit is observed and the independent noise has rate eta. -/
def bitError (eta : ℚ) (bit answer : Bool) : ℚ :=
  if bit = answer then eta else 1 - eta

def unseenError (eta : ℚ) (answer : Bool) : ℚ :=
  (bitError eta false answer + bitError eta true answer) / 2

theorem unseen_fair (eta : ℚ) (answer : Bool) : unseenError eta answer = 1 / 2 := by
  cases answer <;> norm_num [unseenError, bitError]

theorem observed_error_lower (eta : ℚ) (h : eta ≤ 1 / 2) (bit answer : Bool) :
    eta ≤ bitError eta bit answer := by
  cases bit <;> cases answer <;> simp [bitError] <;> linarith

theorem observed_correct (eta : ℚ) (bit : Bool) : bitError eta bit bit = eta := by
  simp [bitError]

/-- Conditional expected error for a fixed pointer and two precommitted cells.
The predictor sees the free pointer and exactly the selected bits. When the
addresses coincide, the same bit is supplied in both observation slots. -/
def conditionalError {n : ℕ} (eta : ℚ) (a b i : Fin n)
    (predict : Fin n → Bool → Bool → Bool) (x y : Bool) : ℚ :=
  let observedB := if a = b then x else y
  let answer := predict i x observedB
  if i = a then bitError eta x answer
  else if i = b then bitError eta observedB answer
  else unseenError eta answer

def conditionalRisk {n : ℕ} (eta : ℚ) (a b i : Fin n)
    (predict : Fin n → Bool → Bool → Bool) : ℚ :=
  (conditionalError eta a b i predict false false +
   conditionalError eta a b i predict false true +
   conditionalError eta a b i predict true false +
   conditionalError eta a b i predict true true) / 4

theorem conditional_risk_lower {n : ℕ} (eta : ℚ) (a b i : Fin n)
    (predict : Fin n → Bool → Bool → Bool) (heta : eta ≤ 1 / 2) :
    (if i = a ∨ i = b then eta else 1 / 2) ≤ conditionalRisk eta a b i predict := by
  by_cases ha : i = a
  · have h1 := observed_error_lower eta heta false (predict i false (if a = b then false else false))
    have h2 := observed_error_lower eta heta false (predict i false (if a = b then false else true))
    have h3 := observed_error_lower eta heta true (predict i true (if a = b then true else false))
    have h4 := observed_error_lower eta heta true (predict i true (if a = b then true else true))
    simp only [ha] at h1 h2 h3 h4
    simp only [conditionalRisk, conditionalError, ha, ite_true, true_or]
    linarith
  · by_cases hb : i = b
    · have h1 := observed_error_lower eta heta (if a = b then false else false) (predict i false (if a = b then false else false))
      have h2 := observed_error_lower eta heta (if a = b then false else true) (predict i false (if a = b then false else true))
      have h3 := observed_error_lower eta heta (if a = b then true else false) (predict i true (if a = b then true else false))
      have h4 := observed_error_lower eta heta (if a = b then true else true) (predict i true (if a = b then true else true))
      simp only [hb] at ha h1 h2 h3 h4 ⊢
      simp only [conditionalRisk, conditionalError, ha, ite_true, ite_false, false_or]
      linarith
    · norm_num [conditionalRisk, conditionalError, ha, hb, unseen_fair]

/-- A reduced world supplies three independent fair bits. On a repeated
address the second observed bit equals the first, and on a hit the target is
the observed bit. The third bit is used only on a miss. -/
def worldError {n : ℕ} (eta : ℚ) (a b i : Fin n)
    (predict : Fin n → Bool → Bool → Bool) (x y z : Bool) : ℚ :=
  let observedB := if a = b then x else y
  let target := if i = a then x else if i = b then observedB else z
  bitError eta target (predict i x observedB)

def reducedWorldRisk {n : ℕ} (eta : ℚ) (a b i : Fin n)
    (predict : Fin n → Bool → Bool → Bool) : ℚ :=
  (worldError eta a b i predict false false false + worldError eta a b i predict false false true +
   worldError eta a b i predict false true false + worldError eta a b i predict false true true +
   worldError eta a b i predict true false false + worldError eta a b i predict true false true +
   worldError eta a b i predict true true false + worldError eta a b i predict true true true) / 8

theorem reduced_worlds_equal_conditional {n : ℕ} (eta : ℚ) (a b i : Fin n)
    (predict : Fin n → Bool → Bool → Bool) :
    reducedWorldRisk eta a b i predict = conditionalRisk eta a b i predict := by
  by_cases hab : a = b <;> by_cases ha : i = a <;> by_cases hb : i = b <;>
    simp_all [reducedWorldRisk, worldError, conditionalRisk, conditionalError, unseenError] <;> ring

/-- The probability of a hit is at most p. The local error bounds yield this risk. -/
def mixtureLoss (H eta p : ℚ) : ℚ := H * (p * eta + (1 - p) / 2)

theorem mixture_gap (H eta p bound : ℚ)
    (hH : 0 ≤ H) (heta : eta ≤ 1 / 2) (hp : p ≤ bound) :
    H * eta + H * (1 / 2 - eta) * (1 - bound) ≤ mixtureLoss H eta p := by
  unfold mixtureLoss
  have hm : 0 ≤ (bound - p) * (1 / 2 - eta) := mul_nonneg (by linarith) (by linarith)
  have hh := mul_nonneg hH hm
  nlinarith

/-- Two addresses, including a repeated address, cover at most two payload cells. -/
theorem two_addresses_card {n : ℕ} (a b : Fin n) : ({a, b} : Finset (Fin n)).card ≤ 2 := by
  classical
  by_cases h : a = b
  · subst b
    simp
  · simp [h]

/-- Risk obtained from the hit count when the pointer is revealed for free. -/
def grantedPointerBayesRisk (H eta : ℚ) {n : ℕ} (a b : Fin n) : ℚ :=
  mixtureLoss H eta (({a, b} : Finset (Fin n)).card / (n : ℚ))

theorem granted_pointer_formula_bound (H eta : ℚ) {n : ℕ} (a b : Fin n)
    (hn : 0 < n) (hH : 0 ≤ H) (heta : eta ≤ 1 / 2) :
    H * eta + H * (1 / 2 - eta) * (1 - 2 / (n : ℚ)) ≤
      grantedPointerBayesRisk H eta a b := by
  unfold grantedPointerBayesRisk
  apply mixture_gap H eta _ _ hH heta
  apply div_le_div_of_nonneg_right
  · exact_mod_cast two_addresses_card a b
  · exact_mod_cast Nat.le_of_lt hn

/-- Uniform average over pointers; the local bit average is inside conditionalRisk. -/
def fixedReaderRisk (H eta : ℚ) {n : ℕ} (a b : Fin n)
    (predict : Fin n → Bool → Bool → Bool) : ℚ :=
  H * (∑ i : Fin n, conditionalRisk eta a b i predict) / (n : ℚ)

theorem fixed_reader_lower (H eta : ℚ) {n : ℕ} (a b : Fin n)
    (predict : Fin n → Bool → Bool → Bool)
    (hn : 0 < n) (hH : 0 ≤ H) (heta : eta ≤ 1 / 2) :
    H * eta + H * (1 / 2 - eta) * (1 - 2 / (n : ℚ)) ≤
      fixedReaderRisk H eta a b predict := by
  let hit : Fin n → ℚ := fun i => if i = a ∨ i = b then 1 else 0
  have pointwise (i : Fin n) :
      1 / 2 - hit i * (1 / 2 - eta) ≤ conditionalRisk eta a b i predict := by
    have h := conditional_risk_lower eta a b i predict heta
    by_cases hi : i = a ∨ i = b <;> simp [hit, hi] at h ⊢ <;> linarith
  have sum_bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise i)
  have filter_eq : Finset.univ.filter (fun i : Fin n => i = a ∨ i = b) = {a, b} := by
    ext i
    simp
  have sum_hit : (∑ i : Fin n, hit i) = (({a, b} : Finset (Fin n)).card : ℚ) := by
    dsimp [hit]
    rw [Finset.sum_boole, filter_eq]
  have simplified :
      (n : ℚ) / 2 - (({a, b} : Finset (Fin n)).card : ℚ) * (1 / 2 - eta) ≤
        ∑ i : Fin n, conditionalRisk eta a b i predict := by
    simpa [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_hit, div_eq_mul_inv] using sum_bound
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hcard : ((({a, b} : Finset (Fin n)).card : ℕ) : ℚ) ≤ 2 := by
    exact_mod_cast two_addresses_card a b
  have hprod : 0 ≤ (2 - (({a, b} : Finset (Fin n)).card : ℚ)) * (1 / 2 - eta) :=
    mul_nonneg (by linarith) (by linarith)
  unfold fixedReaderRisk
  apply (le_div_iff₀ hnq).2
  have hscaled := mul_nonneg hH (show 0 ≤ (∑ i : Fin n, conditionalRisk eta a b i predict) -
      ((n : ℚ) / 2 - 2 * (1 / 2 - eta)) by linarith)
  field_simp
  nlinarith

/-- The same risk computed by enumerating the eight reduced fair-bit worlds. -/
def reducedFixedRisk (H eta : ℚ) {n : ℕ} (a b : Fin n)
    (predict : Fin n → Bool → Bool → Bool) : ℚ :=
  H * (∑ i : Fin n, reducedWorldRisk eta a b i predict) / (n : ℚ)

theorem reduced_fixed_risk_lower (H eta : ℚ) {n : ℕ} (a b : Fin n)
    (predict : Fin n → Bool → Bool → Bool)
    (hn : 0 < n) (hH : 0 ≤ H) (heta : eta ≤ 1 / 2) :
    H * eta + H * (1 / 2 - eta) * (1 - 2 / (n : ℚ)) ≤
      reducedFixedRisk H eta a b predict := by
  simpa [reducedFixedRisk, fixedReaderRisk, reduced_worlds_equal_conditional] using
    fixed_reader_lower H eta a b predict hn hH heta

/-- Randomness chooses a fixed pair and reader independently of the archive. -/
def randomizedReaderRisk (H eta : ℚ) {n m : ℕ} (weight : Fin m → ℚ)
    (a b : Fin m → Fin n) (predict : Fin m → Fin n → Bool → Bool → Bool) : ℚ :=
  ∑ j : Fin m, weight j * fixedReaderRisk H eta (a j) (b j) (predict j)

theorem randomized_reader_lower (H eta : ℚ) {n m : ℕ} (weight : Fin m → ℚ)
    (a b : Fin m → Fin n) (predict : Fin m → Fin n → Bool → Bool → Bool)
    (hn : 0 < n) (hH : 0 ≤ H) (heta : eta ≤ 1 / 2)
    (hw : ∀ j, 0 ≤ weight j) (hsum : ∑ j : Fin m, weight j = 1) :
    H * eta + H * (1 / 2 - eta) * (1 - 2 / (n : ℚ)) ≤
      randomizedReaderRisk H eta weight a b predict := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (fixed_reader_lower H eta (a j) (b j) (predict j) hn hH heta) (hw j))
  unfold randomizedReaderRisk
  simpa [← Finset.sum_mul, hsum] using hs

def adaptiveLoss (H eta : ℚ) {n : ℕ} (i : Fin n) (x : Fin n → Bool) : ℚ :=
  H * bitError eta (x i) (adaptiveAnswer (adaptiveTranscript i x))

theorem adaptive_loss (H eta : ℚ) {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    adaptiveLoss H eta i x = H * eta := by
  simp [adaptiveLoss, adaptive_reads_addressed_bit, observed_correct]

/-- Even a reader of the whole archive cannot beat the independent noise. -/
theorem full_archive_lower (H eta : ℚ) {n : ℕ} (i : Fin n) (x : Fin n → Bool)
    (predict : Fin n → (Fin n → Bool) → Bool) (hH : 0 ≤ H) (heta : eta ≤ 1 / 2) :
    H * eta ≤ H * bitError eta (x i) (predict i x) :=
  mul_le_mul_of_nonneg_left (observed_error_lower eta heta (x i) (predict i x)) hH

/-- A concrete reader for addresses 0 and 1, used to check small instances. -/
def sampleReader {n : ℕ} (a b i : Fin n) (x y : Bool) : Bool :=
  if i = a then x else if i = b then y else false

example : reducedFixedRisk 3 0 (0 : Fin 3) 1 (sampleReader 0 1) = 1 / 2 := by
  norm_num [reducedFixedRisk, Fin.sum_univ_succ, reducedWorldRisk, worldError, sampleReader, bitError]
example : reducedFixedRisk 3 (1 / 4) (0 : Fin 3) 1 (sampleReader 0 1) = 1 := by
  norm_num [reducedFixedRisk, Fin.sum_univ_succ, reducedWorldRisk, worldError, sampleReader, bitError]
example : reducedFixedRisk 3 0 (0 : Fin 4) 1 (sampleReader 0 1) = 3 / 4 := by
  norm_num [reducedFixedRisk, Fin.sum_univ_succ, reducedWorldRisk, worldError, sampleReader, bitError]
example : reducedFixedRisk 3 (1 / 4) (0 : Fin 4) 1 (sampleReader 0 1) = 9 / 8 := by
  norm_num [reducedFixedRisk, Fin.sum_univ_succ, reducedWorldRisk, worldError, sampleReader, bitError]

#print axioms full_archive_lower
#print axioms reduced_worlds_equal_conditional
#print axioms reduced_fixed_risk_lower
#print axioms randomized_reader_lower
#print axioms adaptive_loss
#print axioms fixed_reader_lower
#print axioms conditional_risk_lower
#print axioms granted_pointer_formula_bound
#print axioms adaptive_reads_addressed_bit
#print axioms unseen_fair
#print axioms observed_error_lower
#print axioms observed_correct
#print axioms mixture_gap
#print axioms two_addresses_card

end TaskMemManuscript.AdaptiveAddress
