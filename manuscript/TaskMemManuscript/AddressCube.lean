import TaskMemManuscript.AdaptiveAddress
import Mathlib.Basic.Real.Basic

open scoped BigOperators

namespace TaskMemManuscript.AdaptiveAddress

noncomputable section

/-- Flip one payload coordinate. -/
def flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)

theorem flip_at {n : ℕ} (i : Fin n) (x : Fin n → Bool) : flip i x i = !x i := by
  simp [flip]

theorem flip_other {n : ℕ} (i j : Fin n) (x : Fin n → Bool) (h : j ≠ i) :
    flip i x j = x j := by
  simp [flip, h]

theorem flip_involution {n : ℕ} (i : Fin n) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
  · simp [flip, h]

/-- Error after averaging independent Bernoulli noise of rate eta. -/
def realBitError (eta : ℝ) (bit answer : Bool) : ℝ :=
  if bit = answer then eta else 1 - eta

theorem real_error_lower (eta : ℝ) (h : eta ≤ 1 / 2) (bit answer : Bool) :
    eta ≤ realBitError eta bit answer := by
  cases bit <;> cases answer <;> simp [realBitError] <;> linarith

theorem real_error_flip (eta : ℝ) (bit answer : Bool) :
    realBitError eta bit answer + realBitError eta (!bit) answer = 1 := by
  cases bit <;> cases answer <;> simp [realBitError]

def cubeError {n : ℕ} (eta : ℝ) (a b i : Fin n)
    (reader : Fin n → Bool → Bool → Bool) (x : Fin n → Bool) : ℝ :=
  realBitError eta (x i) (reader i (x a) (x b))

def cubeLocalRisk {n : ℕ} (eta : ℝ) (a b i : Fin n)
    (reader : Fin n → Bool → Bool → Bool) : ℝ :=
  (∑ x : Fin n → Bool, cubeError eta a b i reader x) /
    (Fintype.card (Fin n → Bool) : ℝ)

theorem cube_miss_exact {n : ℕ} (eta : ℝ) (a b i : Fin n)
    (reader : Fin n → Bool → Bool → Bool) (ha : i ≠ a) (hb : i ≠ b) :
    cubeLocalRisk eta a b i reader = 1 / 2 := by
  classical
  let f := cubeError eta a b i reader
  have hpair (x : Fin n → Bool) : f x + f (flip i x) = 1 := by
    dsimp [f, cubeError]
    rw [flip_at, flip_other i a x (Ne.symm ha), flip_other i b x (Ne.symm hb)]
    exact real_error_flip eta (x i) (reader i (x a) (x b))
  have hsum : (∑ x, f (flip i x)) = ∑ x, f x :=
    (flip_involution i).bijective.sum_comp f
  have htotal : (∑ x, f x) + (∑ x, f x) = (Fintype.card (Fin n → Bool) : ℝ) := by
    calc
      (∑ x, f x) + (∑ x, f x) = (∑ x, f x) + (∑ x, f (flip i x)) := by rw [hsum]
      _ = ∑ x, (f x + f (flip i x)) := by rw [Finset.sum_add_distrib]
      _ = _ := by simp [hpair]
  have hc : (0 : ℝ) < Fintype.card (Fin n → Bool) := by
    exact_mod_cast (Fintype.card_pos (α := Fin n → Bool))
  dsimp [cubeLocalRisk]
  change (∑ x, f x) / _ = _
  apply (div_eq_iff (ne_of_gt hc)).2
  linarith

theorem cube_local_lower {n : ℕ} (eta : ℝ) (a b i : Fin n)
    (reader : Fin n → Bool → Bool → Bool) (heta : eta ≤ 1 / 2) :
    (if i = a ∨ i = b then eta else 1 / 2) ≤ cubeLocalRisk eta a b i reader := by
  classical
  by_cases hi : i = a ∨ i = b
  · simp only [hi, ite_true]
    have hc : (0 : ℝ) < Fintype.card (Fin n → Bool) := by
      exact_mod_cast (Fintype.card_pos (α := Fin n → Bool))
    apply (le_div_iff₀ hc).2
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun (x : Fin n → Bool) _ =>
      real_error_lower eta heta (x i) (reader i (x a) (x b)))
    simpa [cubeLocalRisk, cubeError, mul_comm] using hs
  · push Not at hi
    simp [hi, cube_miss_exact eta a b i reader hi.1 hi.2]


/-- Uniform pointer and uniform payload cube, with independent reader randomness outside. -/
def cubeFixedRisk (H eta : ℝ) {n : ℕ} (a b : Fin n)
    (reader : Fin n → Bool → Bool → Bool) : ℝ :=
  H * (∑ i : Fin n, cubeLocalRisk eta a b i reader) / (n : ℝ)

theorem cube_fixed_lower (H eta : ℝ) {n : ℕ} (a b : Fin n)
    (reader : Fin n → Bool → Bool → Bool)
    (hn : 0 < n) (hH : 0 ≤ H) (heta : eta ≤ 1 / 2) :
    H * eta + H * (1 / 2 - eta) * (1 - 2 / (n : ℝ)) ≤
      cubeFixedRisk H eta a b reader := by
  classical
  let hit : Fin n → ℝ := fun i => if i = a ∨ i = b then 1 else 0
  have pointwise (i : Fin n) :
      1 / 2 - hit i * (1 / 2 - eta) ≤ cubeLocalRisk eta a b i reader := by
    have h := cube_local_lower eta a b i reader heta
    by_cases hi : i = a ∨ i = b <;> simp [hit, hi] at h ⊢ <;> linarith
  have sum_bound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pointwise i)
  have filter_eq : Finset.univ.filter (fun i : Fin n => i = a ∨ i = b) = {a, b} := by
    ext i
    simp
  have sum_hit : (∑ i : Fin n, hit i) = (({a, b} : Finset (Fin n)).card : ℝ) := by
    dsimp [hit]
    rw [Finset.sum_boole, filter_eq]
  have simplified :
      (n : ℝ) / 2 - (({a, b} : Finset (Fin n)).card : ℝ) * (1 / 2 - eta) ≤
        ∑ i : Fin n, cubeLocalRisk eta a b i reader := by
    simpa [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_hit, div_eq_mul_inv] using sum_bound
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : ((({a, b} : Finset (Fin n)).card : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast two_addresses_card a b
  have hprod : 0 ≤ (2 - (({a, b} : Finset (Fin n)).card : ℝ)) * (1 / 2 - eta) :=
    mul_nonneg (by linarith) (by linarith)
  unfold cubeFixedRisk
  apply (le_div_iff₀ hnr).2
  have hscaled := mul_nonneg hH (show 0 ≤ (∑ i : Fin n, cubeLocalRisk eta a b i reader) -
      ((n : ℝ) / 2 - 2 * (1 / 2 - eta)) by linarith)
  field_simp
  nlinarith

def cubeMixedRisk (H eta : ℝ) {n m : ℕ} (weight : Fin m → ℝ)
    (a b : Fin m → Fin n) (reader : Fin m → Fin n → Bool → Bool → Bool) : ℝ :=
  ∑ j : Fin m, weight j * cubeFixedRisk H eta (a j) (b j) (reader j)

theorem cube_mixed_lower (H eta : ℝ) {n m : ℕ} (weight : Fin m → ℝ)
    (a b : Fin m → Fin n) (reader : Fin m → Fin n → Bool → Bool → Bool)
    (hn : 0 < n) (hH : 0 ≤ H) (heta : eta ≤ 1 / 2)
    (hw : ∀ j, 0 ≤ weight j) (hsum : ∑ j : Fin m, weight j = 1) :
    H * eta + H * (1 / 2 - eta) * (1 - 2 / (n : ℝ)) ≤
      cubeMixedRisk H eta weight a b reader := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (cube_fixed_lower H eta (a j) (b j) (reader j) hn hH heta) (hw j))
  unfold cubeMixedRisk
  simpa [← Finset.sum_mul, hsum] using hs

/-- Adaptive access reads the target, so its noise-averaged loss is pointwise exact. -/
theorem cube_adaptive_exact (H eta : ℝ) {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    H * realBitError eta (x i) (adaptiveAnswer (adaptiveTranscript i x)) = H * eta := by
  simp [adaptive_reads_addressed_bit, realBitError]

/-- Averaging a function with its coordinate flip leaves its uniform cube sum unchanged. -/
def flipAverage {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ := (f x + f (flip i x)) / 2

theorem sum_flipAverage {n : ℕ} (i : Fin n) (f : (Fin n → Bool) → ℝ) :
    (∑ x, flipAverage i f x) = ∑ x, f x := by
  classical
  have h := (flip_involution i).bijective.sum_comp f
  simp only [flipAverage, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, h]
  ring

def realWorldError {n : ℕ} (eta : ℝ) (a b i : Fin n)
    (reader : Fin n → Bool → Bool → Bool) (x y z : Bool) : ℝ :=
  let observedB := if a = b then x else y
  let target := if i = a then x else if i = b then observedB else z
  realBitError eta target (reader i x observedB)

def realReducedRisk {n : ℕ} (eta : ℝ) (a b i : Fin n)
    (reader : Fin n → Bool → Bool → Bool) : ℝ :=
  (realWorldError eta a b i reader false false false + realWorldError eta a b i reader false false true +
   realWorldError eta a b i reader false true false + realWorldError eta a b i reader false true true +
   realWorldError eta a b i reader true false false + realWorldError eta a b i reader true false true +
   realWorldError eta a b i reader true true false + realWorldError eta a b i reader true true true) / 8

theorem flip_average_reduced {n : ℕ} (eta : ℝ) (a b i : Fin n)
    (reader : Fin n → Bool → Bool → Bool) (x : Fin n → Bool) :
    flipAverage a (flipAverage b (flipAverage i (cubeError eta a b i reader))) x =
      realReducedRisk eta a b i reader := by
  classical
  by_cases hab : a = b <;> by_cases ha : i = a <;> by_cases hb : i = b
  all_goals
    try have hba : b ≠ a := Ne.symm hab
    try have hai : a ≠ i := Ne.symm ha
    try have hbi : b ≠ i := Ne.symm hb
    cases hxa : x a <;> cases hxb : x b <;> cases hxi : x i <;>
      simp_all [flipAverage, cubeError, flip, Function.update_apply, realReducedRisk, realWorldError] <;> ring

theorem cube_reduced_equal {n : ℕ} (eta : ℝ) (a b i : Fin n)
    (reader : Fin n → Bool → Bool → Bool) :
    cubeLocalRisk eta a b i reader = realReducedRisk eta a b i reader := by
  classical
  have hs : (∑ x, flipAverage a (flipAverage b (flipAverage i (cubeError eta a b i reader))) x) =
      ∑ x, cubeError eta a b i reader x := by
    rw [sum_flipAverage, sum_flipAverage, sum_flipAverage]
  have hc : (0 : ℝ) < Fintype.card (Fin n → Bool) := by
    exact_mod_cast (Fintype.card_pos (α := Fin n → Bool))
  unfold cubeLocalRisk
  rw [← hs]
  simp only [flip_average_reduced, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem real_error_rat (eta : ℚ) (bit answer : Bool) :
    realBitError (eta : ℝ) bit answer = (bitError eta bit answer : ℝ) := by
  cases bit <;> cases answer <;> simp [realBitError, bitError]

/-- The full cube has exactly the risk of the existing eight-world model. -/
theorem cube_equals_existing_reduced {n : ℕ} (eta : ℚ) (a b i : Fin n)
    (reader : Fin n → Bool → Bool → Bool) :
    cubeLocalRisk (eta : ℝ) a b i reader = (reducedWorldRisk eta a b i reader : ℝ) := by
  rw [cube_reduced_equal]
  simp [realReducedRisk, realWorldError, reducedWorldRisk, worldError, real_error_rat]

theorem cube_mixed_excess (H eta : ℝ) {n m : ℕ} (weight : Fin m → ℝ)
    (a b : Fin m → Fin n) (reader : Fin m → Fin n → Bool → Bool → Bool)
    (hn : 0 < n) (hH : 0 ≤ H) (heta : eta ≤ 1 / 2)
    (hw : ∀ j, 0 ≤ weight j) (hsum : ∑ j : Fin m, weight j = 1) :
    H * (1 / 2 - eta) * (1 - 2 / (n : ℝ)) ≤
      cubeMixedRisk H eta weight a b reader - H * eta := by
  have h := cube_mixed_lower H eta weight a b reader hn hH heta hw hsum
  linarith

theorem cube_full_archive_lower (H eta : ℝ) {n : ℕ} (i : Fin n) (x : Fin n → Bool)
    (reader : Fin n → (Fin n → Bool) → Bool) (hH : 0 ≤ H) (heta : eta ≤ 1 / 2) :
    H * eta ≤ H * realBitError eta (x i) (reader i x) :=
  mul_le_mul_of_nonneg_left (real_error_lower eta heta (x i) (reader i x)) hH

#print axioms cube_equals_existing_reduced
#print axioms cube_mixed_excess
#print axioms cube_full_archive_lower
#print axioms cube_reduced_equal
#print axioms cube_miss_exact
#print axioms cube_fixed_lower
#print axioms cube_mixed_lower
#print axioms cube_adaptive_exact

end
end TaskMemManuscript.AdaptiveAddress
