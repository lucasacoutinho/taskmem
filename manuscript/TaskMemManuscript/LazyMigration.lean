import CausalMemory.Register
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace TaskMemManuscript.LazyMigration

-- Lists are newest first; the public initial value of the actual process is zero.
def applyBits (r : ℝ) : List Bool → ℝ → ℝ
  | [], x => x
  | b :: bs, x => r * applyBits r bs x + (if b then 1-r else 0)

def lower (r : ℝ) (bits : List Bool) : ℝ := applyBits r bits 0
def upper (r : ℝ) (bits : List Bool) : ℝ := applyBits r bits 1
noncomputable def middle (r : ℝ) (bits : List Bool) : ℝ := (lower r bits + upper r bits) / 2

-- Executable exact-rational midpoint; casting it into the real model is proved below.
def rationalApply (r : ℚ) : List Bool → ℚ → ℚ
  | [], x => x
  | b :: bs, x => r * rationalApply r bs x + (if b then 1-r else 0)

def rationalMiddle (r : ℚ) (bits : List Bool) : ℚ :=
  (rationalApply r bits 0 + rationalApply r bits 1) / 2

theorem rational_apply_cast (r x : ℚ) (bits : List Bool) :
    (rationalApply r bits x : ℝ) = applyBits (r : ℝ) bits (x : ℝ) := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [rationalApply, applyBits, ih]

theorem rational_middle_cast (r : ℚ) (bits : List Bool) :
    (rationalMiddle r bits : ℝ) = middle (r : ℝ) bits := by
  simp [rationalMiddle, middle, lower, upper, rational_apply_cast]

example : rationalMiddle (1/2) [true, false, true] = 11/16 := by
  norm_num [rationalMiddle, rationalApply]

def retained (history : List Bool) (width age : ℕ) : List Bool :=
  (history.take width).drop age

def effectiveWidth (old new lag : ℕ) : ℕ := min (old + lag) new

def push (capacity : ℕ) (event : Bool) (known : List Bool) : List Bool :=
  (event :: known).take capacity

theorem apply_append (r : ℝ) (a b : List Bool) (x : ℝ) :
    applyBits r (a ++ b) x = applyBits r a (applyBits r b x) := by
  induction a with
  | nil => rfl
  | cons a as ih => simp [applyBits, ih]

theorem apply_mono {r : ℝ} (hr : 0 ≤ r) (bits : List Bool) {x y : ℝ} (h : x ≤ y) :
    applyBits r bits x ≤ applyBits r bits y := by
  induction bits with
  | nil => exact h
  | cons b bs ih =>
    simp only [applyBits]
    exact add_le_add (mul_le_mul_of_nonneg_left ih hr) le_rfl

theorem apply_unit {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (bits : List Bool)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ applyBits r bits x ∧ applyBits r bits x ≤ 1 := by
  induction bits with
  | nil => exact ⟨hx, hx1⟩
  | cons b bs ih =>
    have h0 := mul_nonneg hr ih.1
    have h1 := mul_le_mul_of_nonneg_left ih.2 hr
    cases b <;> simp only [applyBits, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

theorem interval_width (r : ℝ) (bits : List Bool) :
    upper r bits - lower r bits = r ^ bits.length := by
  induction bits with
  | nil => norm_num [upper, lower, applyBits]
  | cons b bs ih =>
    simp only [upper, lower, applyBits, List.length_cons, pow_succ] at *
    rw [← ih]
    ring

theorem interval_nested {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (common extra : List Bool) :
    lower r common ≤ lower r (common ++ extra) ∧
    upper r (common ++ extra) ≤ upper r common := by
  have hlo := (apply_unit hr hr1 extra (x := 0) (by norm_num) (by norm_num)).1
  have hhi := (apply_unit hr hr1 extra (x := 1) (by norm_num) (by norm_num)).2
  simp only [lower, upper, apply_append]
  exact ⟨apply_mono hr common hlo, apply_mono hr common hhi⟩

theorem target_in_interval {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (known older : List Bool) :
    lower r known ≤ CausalMemory.Binary.value r (known ++ older) ∧
    CausalMemory.Binary.value r (known ++ older) ≤ upper r known := by
  have hval (h : List Bool) : CausalMemory.Binary.value r h = applyBits r h 0 := by
    induction h with
    | nil => rfl
    | cons b bs ih => simp [CausalMemory.Binary.value, applyBits, ih]
  rw [hval, apply_append]
  have hu := apply_unit hr hr1 older (x := 0) (by norm_num) (by norm_num)
  exact ⟨apply_mono hr known hu.1, apply_mono hr known hu.2⟩

-- Fine interval is an extension of the coarse interval along one history.
theorem reachable_nested {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (history : List Bool) (small big age : ℕ) (h : small ≤ big) :
    lower r (retained history small age) ≤ lower r (retained history big age) ∧
    upper r (retained history big age) ≤ upper r (retained history small age) := by
  have hp : retained history small age =
      (retained history big age).take (small-age) := by
    simp [retained, List.drop_take, List.take_take, Nat.min_eq_left (Nat.sub_le_sub_right h age)]
  have hn := interval_nested hr hr1 ((retained history big age).take (small-age))
      ((retained history big age).drop (small-age))
  simp only [List.take_append_drop] at hn
  rw [hp]
  exact hn

-- Public zero padding preserves the initialized recurrence at every valid age.
theorem zero_padding_value (r : ℝ) (history : List Bool) (padding age : ℕ)
    (valid : age ≤ history.length) :
    CausalMemory.Binary.value r ((history ++ List.replicate padding false).drop age) =
      CausalMemory.Binary.value r (history.drop age) := by
  have hv (bits : List Bool) : CausalMemory.Binary.value r bits = applyBits r bits 0 := by
    induction bits with
    | nil => rfl
    | cons b bs ih => simp [CausalMemory.Binary.value, applyBits, ih]
  have hz : applyBits r (List.replicate padding false) 0 = 0 := by
    induction padding with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, applyBits, ih]
  rw [List.drop_append_of_le_length valid, hv, apply_append, hz, ← hv]

-- A point in the fine interval gives a same-path loss bound, even if signed loss difference is negative.
theorem midpoint_loss_difference (lo hi fineLo fineHi target : ℝ)
    (hlo : lo ≤ fineLo) (hhi : fineHi ≤ hi)
    (htlo : fineLo ≤ target) (hthi : target ≤ fineHi) :
    (target - (lo+hi)/2)^2 - (target - (fineLo+fineHi)/2)^2 ≤
      ((hi-lo)^2 - (fineHi-fineLo)^2)/4 := by
  have h₁ : 0 ≤ (fineLo-lo) * (target-fineLo) := mul_nonneg (by linarith) (by linarith)
  have h₂ : 0 ≤ (hi-fineHi) * (fineHi-target) := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem fill (old new lag : ℕ) (h : old ≤ new) (ht : new-old ≤ lag) :
    effectiveWidth old new lag = new := by
  simp [effectiveWidth, Nat.min_eq_right (by omega : new ≤ old + lag)]

theorem suffix_length (history : List Bool) (width age : ℕ) :
    (retained history width age).length = min width history.length - age := by
  simp [retained]

-- One incoming event grows the known suffix by one, capped at the new width.
theorem push_retained (history : List Bool) (old new : ℕ) (event : Bool) :
    push new event (history.take old) = (event :: history).take (min (old+1) new) := by
  cases new with
  | zero => simp [push]
  | succ new =>
    have hm : min (old+1) (new+1) = min old new + 1 := by omega
    simp [push, hm, List.take_take, Nat.min_comm]

def advance (capacity : ℕ) (events : List Bool) (known : List Bool) : List Bool :=
  events.foldl (fun state event => push capacity event state) known

theorem advance_retained (events history : List Bool) (old new : ℕ) (h : old ≤ new) :
    advance new events (history.take old) =
      (events.reverse ++ history).take (effectiveWidth old new events.length) := by
  induction events generalizing history old with
  | nil => simp [advance, effectiveWidth, Nat.min_eq_left h]
  | cons event events ih =>
    have hcap : min (old+1) new ≤ new := min_le_right _ _
    have heq : min (min (old+1) new + events.length) new =
        min (old+(events.length+1)) new := by omega
    simp only [advance, List.foldl_cons, push_retained]
    rw [← advance, ih (event :: history) (min (old+1) new) hcap]
    simp only [effectiveWidth, List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [heq]

-- A finite valid history supplies the same target for both widths.
theorem reachable_loss_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (history : List Bool) (small big age : ℕ) (h : small ≤ big) :
    let coarse := retained history small age
    let fine := retained history big age
    let target := CausalMemory.Binary.value r (history.drop age)
    (target - middle r coarse)^2 - (target - middle r fine)^2 ≤
      (r ^ (2 * (min small history.length - age)) -
       r ^ (2 * (min big history.length - age))) / 4 := by
  dsimp only
  have hn := reachable_nested hr hr1 history small big age h
  have heq : history.drop age = retained history big age ++
      (history.drop age).drop (big-age) := by
    simp only [retained, List.drop_take]
    exact (List.take_append_drop (big-age) (history.drop age)).symm
  have ht := target_in_interval hr hr1 (retained history big age)
      ((history.drop age).drop (big-age))
  rw [← heq] at ht
  have hb := midpoint_loss_difference (lower r (retained history small age))
      (upper r (retained history small age)) (lower r (retained history big age))
      (upper r (retained history big age)) (CausalMemory.Binary.value r (history.drop age))
      hn.1 hn.2 ht.1 ht.2
  rw [interval_width, interval_width, suffix_length, suffix_length] at hb
  simpa [middle, Nat.mul_comm 2, pow_mul] using hb

-- With enough (possibly public-zero-padded) history this is the manuscript formula.
theorem padded_loss_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (history : List Bool) (old new lag age : ℕ)
    (hlen : new ≤ history.length) :
    let coarse := retained history (effectiveWidth old new lag) age
    let fine := retained history new age
    let target := CausalMemory.Binary.value r (history.drop age)
    (target - middle r coarse)^2 - (target - middle r fine)^2 ≤
      (r ^ (2 * (effectiveWidth old new lag-age)) - r ^ (2 * (new-age))) / 4 := by
  have hw : effectiveWidth old new lag ≤ new := min_le_right _ _
  have hb := reachable_loss_bound hr hr1 history (effectiveWidth old new lag) new age hw
  simpa [Nat.min_eq_left hlen, Nat.min_eq_left (le_trans hw hlen)] using hb

noncomputable def burnBound (r : ℝ) (old new lag age : ℕ) : ℝ :=
  (r ^ (2 * (effectiveWidth old new lag - age)) - r ^ (2 * (new-age))) / 4

theorem burn_after_fill (r : ℝ) (old new lag age : ℕ) (h : old ≤ new)
    (ht : new-old ≤ lag) : burnBound r old new lag age = 0 := by
  simp [burnBound, fill old new lag h ht]

theorem burn_step_le_quarter {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (old new lag age : ℕ) : burnBound r old new lag age ≤ 1/4 := by
  have hp : r ^ (2 * (effectiveWidth old new lag-age)) ≤ 1 := pow_le_one₀ hr hr1
  have hn : 0 ≤ r ^ (2 * (new-age)) := pow_nonneg hr _
  unfold burnBound
  linarith

theorem cumulative_burn_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (old new : ℕ) (age : ℕ → ℕ) :
    (∑ lag ∈ Finset.range (new-old), burnBound r old new lag (age lag)) ≤
      ((new-old : ℕ) : ℝ)/4 := by
  calc
    _ ≤ ∑ _lag ∈ Finset.range (new-old), (1/4 : ℝ) :=
      Finset.sum_le_sum (fun lag _ => burn_step_le_quarter hr hr1 old new lag (age lag))
    _ = _ := by simp [div_eq_mul_inv]

noncomputable def realizedExcess (r : ℝ) (old new lag age : ℕ) (history : List Bool) : ℝ :=
  let target := CausalMemory.Binary.value r (history.drop age)
  (target - middle r (retained history (effectiveWidth old new lag) age))^2 -
    (target - middle r (retained history new age))^2

theorem cumulative_realized_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (old new : ℕ) (age : ℕ → ℕ) (histories : ℕ → List Bool)
    (hlen : ∀ lag, new ≤ (histories lag).length) :
    (∑ lag ∈ Finset.range (new-old), realizedExcess r old new lag (age lag) (histories lag)) ≤
      ((new-old : ℕ) : ℝ)/4 := by
  calc
    _ ≤ ∑ lag ∈ Finset.range (new-old), burnBound r old new lag (age lag) := by
      apply Finset.sum_le_sum
      intro lag _
      exact padded_loss_bound hr hr1 (histories lag) old new lag (age lag) (hlen lag)
    _ ≤ _ := cumulative_burn_bound hr hr1 old new age

theorem realized_after_fill (r : ℝ) (old new lag age : ℕ) (history : List Bool)
    (h : old ≤ new) (ht : new-old ≤ lag) :
    realizedExcess r old new lag age history = 0 := by
  simp [realizedExcess, fill old new lag h ht]

theorem weighted_realized_bound {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (old new lag : ℕ) (history : List Bool) (hlen : new ≤ history.length)
    (ages : Finset ℕ) (weight : ℕ → ℝ) (nonneg : ∀ j ∈ ages, 0 ≤ weight j) :
    (∑ j ∈ ages, weight j * realizedExcess r old new lag j history) ≤
      ∑ j ∈ ages, weight j * burnBound r old new lag j := by
  apply Finset.sum_le_sum
  intro j hj
  exact mul_le_mul_of_nonneg_left (padded_loss_bound hr hr1 history old new lag j hlen) (nonneg j hj)

theorem weighted_burn_step {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (old new lag : ℕ) (ages : Finset ℕ) (weight : ℕ → ℝ)
    (nonneg : ∀ j ∈ ages, 0 ≤ weight j) (sum_one : ∑ j ∈ ages, weight j = 1) :
    (∑ j ∈ ages, weight j * burnBound r old new lag j) ≤ 1/4 := by
  calc
    _ ≤ ∑ j ∈ ages, weight j * (1/4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (burn_step_le_quarter hr hr1 old new lag j) (nonneg j hj)
    _ = 1/4 := by rw [← Finset.sum_mul, sum_one]; ring

#print axioms rational_apply_cast
#print axioms rational_middle_cast
#print axioms apply_append
#print axioms apply_mono
#print axioms apply_unit
#print axioms interval_width
#print axioms interval_nested
#print axioms target_in_interval
#print axioms reachable_nested
#print axioms zero_padding_value
#print axioms midpoint_loss_difference
#print axioms fill
#print axioms suffix_length
#print axioms push_retained
#print axioms advance_retained
#print axioms padded_loss_bound
#print axioms reachable_loss_bound
#print axioms burn_after_fill
#print axioms burn_step_le_quarter
#print axioms cumulative_burn_bound
#print axioms cumulative_realized_bound
#print axioms realized_after_fill
#print axioms weighted_realized_bound
#print axioms weighted_burn_step

end TaskMemManuscript.LazyMigration
