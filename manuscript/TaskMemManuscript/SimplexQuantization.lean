import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Executable arithmetic fragments for simplex quantization. Inputs to
`bumpPrefix` are in descending remainder order; the executable rational
midpoint is paired with an interval-membership theorem. -/
namespace TaskMemManuscript.SimplexQuantization

/-- Give one extra unit to each of the first `r` entries. -/
def bumpPrefix : Nat → List Nat → List Nat
  | _, [] => []
  | 0, xs => xs
  | r + 1, x :: xs => (x + 1) :: bumpPrefix r xs

/-- The operation adds exactly `min r xs.length` units. -/
theorem bumpPrefix_sum (r : Nat) (xs : List Nat) :
    (bumpPrefix r xs).sum = xs.sum + min r xs.length := by
  induction xs generalizing r with
  | nil => simp [bumpPrefix]
  | cons x xs ih =>
    cases r with
    | zero => simp [bumpPrefix]
    | succ r => simp [bumpPrefix, ih, Nat.succ_min_succ, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm]

/-- Rational midpoint of bin `i` among `n` equal bins. -/
def midpoint (n i : Nat) : ℚ := (2 * (i : ℚ) + 1) / (2 * (n : ℚ))

/-- Interval membership implies the advertised half-bin coordinate error. -/
theorem midpoint_error (n i : Nat) (x : ℚ) (hn : 0 < n)
    (hl : (i : ℚ) / n ≤ x) (hu : x ≤ ((i : ℚ) + 1) / n) :
    |x - midpoint n i| ≤ 1 / (2 * (n : ℚ)) := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hn0 : (n : ℚ) ≠ 0 := ne_of_gt hnq
  have hm : midpoint n i = (i : ℚ) / n + 1 / (2 * (n : ℚ)) := by
    unfold midpoint
    field_simp
  have he : ((i : ℚ) + 1) / n = (i : ℚ) / n + 2 * (1 / (2 * (n : ℚ))) := by
    field_simp
  rw [hm]
  rw [he] at hu
  apply abs_le.mpr
  constructor <;> linarith

/-- An entry retains its input index for deterministic tie breaking. -/
structure Entry where
  index : Nat
  floor : Nat
  remainder : Nat
  deriving Repr, DecidableEq

def entries (denominator scale : Nat) (numerators : List Nat) : List Entry :=
  numerators.mapIdx fun i n => ⟨i, scale * n / denominator, scale * n % denominator⟩

def remainderOrder (a b : Entry) : Bool :=
  decide (a.remainder > b.remainder ∨ (a.remainder = b.remainder ∧ a.index ≤ b.index))

def indexOrder (a b : Entry) : Bool := decide (a.index ≤ b.index)

def bumpEntries : Nat → List Entry → List Entry
  | _, [] => []
  | 0, xs => xs
  | r + 1, x :: xs => { x with floor := x.floor + 1 } :: bumpEntries r xs

theorem bumpEntries_sum (r : Nat) (xs : List Entry) :
    ((bumpEntries r xs).map Entry.floor).sum =
      (xs.map Entry.floor).sum + min r xs.length := by
  induction xs generalizing r with
  | nil => simp [bumpEntries]
  | cons x xs ih =>
    cases r with
    | zero => simp [bumpEntries]
    | succ r => simp [bumpEntries, ih, Nat.succ_min_succ, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm]

/-- Largest remainders, with ties resolved by input index, returned in input order. -/
def largestRemainder (denominator scale : Nat) (numerators : List Nat) : List Nat :=
  let es := entries denominator scale numerators
  let deficit := scale - (es.map Entry.floor).sum
  let sorted := es.mergeSort remainderOrder
  let rounded := bumpEntries deficit sorted
  (rounded.mergeSort indexOrder).map Entry.floor

theorem bumpEntries_length (r : Nat) (xs : List Entry) :
    (bumpEntries r xs).length = xs.length := by
  induction xs generalizing r with
  | nil => simp [bumpEntries]
  | cons x xs ih =>
    cases r with
    | zero => simp [bumpEntries]
    | succ r => simp [bumpEntries, ih]

theorem largestRemainder_length (denominator scale : Nat) (numerators : List Nat) :
    (largestRemainder denominator scale numerators).length = numerators.length := by
  unfold largestRemainder
  simp only [List.length_map, List.length_mergeSort, bumpEntries_length, entries, List.length_mapIdx]

/-- Conservation provided the computed floors have a feasible deficit. -/
theorem largestRemainder_sum (denominator scale : Nat) (numerators : List Nat)
    (hle : ((entries denominator scale numerators).map Entry.floor).sum ≤ scale)
    (hdef : scale - ((entries denominator scale numerators).map Entry.floor).sum ≤ numerators.length) :
    (largestRemainder denominator scale numerators).sum = scale := by
  let es := entries denominator scale numerators
  let sorted := es.mergeSort remainderOrder
  let deficit := scale - (es.map Entry.floor).sum
  have hsort := List.mergeSort_perm es remainderOrder
  have hsum : (sorted.map Entry.floor).sum = (es.map Entry.floor).sum :=
    (hsort.map Entry.floor).sum_eq
  have hlen : sorted.length = numerators.length := by
    rw [hsort.length_eq]
    simp [es, entries]
  have hout := ((List.mergeSort_perm (bumpEntries deficit sorted) indexOrder).map Entry.floor).sum_eq
  change (((bumpEntries deficit sorted).mergeSort indexOrder).map Entry.floor).sum = scale
  rw [hout, bumpEntries_sum, hsum, hlen, Nat.min_eq_left hdef]
  exact Nat.add_sub_of_le hle

/-- The integer quadratic in the TV estimate has maximum floor(K²/4). -/
theorem quadratic_bound (k r : Nat) (h : r ≤ k) :
    r * (k - r) ≤ k * k / 4 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
  have hs : k - r + r = k := Nat.sub_add_cancel h
  nlinarith [sq_nonneg ((k : ℤ) - 2 * r)]

/-- Exact TV of the executable result against common-denominator inputs. -/
def totalVariation (denominator scale : Nat) (numerators : List Nat) : ℚ :=
  ((numerators.zipWith (fun n c => |(n : ℚ) / denominator - (c : ℚ) / scale|)
      (largestRemainder denominator scale numerators)).sum) / 2

/-- Maximum of the deficit quadratic over attainable deficits. For positive
dimension, the leftmost central maximizer `k / 2` is at most `k - 1`. -/
def massBudget (k m : Nat) : Nat :=
  let peak := min m (k / 2)
  peak * (k - peak)

private theorem quadratic_mono_left (a b k : Nat) (hab : a ≤ b) (hb : 2 * b ≤ k) :
    a * (k - a) ≤ b * (k - b) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hb
  have ha : 2 * (a + x) + y - a = a + 2 * x + y := by omega
  have hax : 2 * (a + x) + y - (a + x) = a + x + y := by omega
  rw [ha, hax]
  nlinarith

theorem quadratic_le_massBudget (k m r : Nat) (hrk : r ≤ k) (hrm : r ≤ m) :
    r * (k - r) ≤ massBudget k m := by
  let a := min r (k - r)
  have ha : a ≤ min m (k / 2) := by dsimp [a]; omega
  have heq : r * (k - r) = a * (k - a) := by
    by_cases h : r ≤ k - r
    · simp [a, Nat.min_eq_left h]
    · rw [show a = k - r from Nat.min_eq_right (by omega), show k - (k - r) = r by omega,
          Nat.mul_comm]
  rw [heq]
  exact quadratic_mono_left a (min m (k / 2)) k ha (by omega)

/-- Uniform TV bound for the executable quantizer on normalized inputs. -/
def MassErrorBound : Prop :=
  ∀ denominator scale : Nat, ∀ numerators : List Nat,
    0 < denominator → 0 < scale → 0 < numerators.length → numerators.sum = denominator →
    totalVariation denominator scale numerators ≤
      (massBudget numerators.length scale : ℚ) /
        ((numerators.length : ℚ) * scale)

/-- Number of weak compositions of `m` into `k` parts, for `k ≥ 1`. -/
def compositionCount (m k : Nat) : Nat := Nat.choose (m + k - 1) (k - 1)

/-- The final arithmetic step of the mass error bound, after the top-remainder
average estimate has been established. -/
theorem quadratic_scaled (k r m : Nat) (h : r ≤ k) :
    ((r * (k - r) : Nat) : ℚ) / ((k : ℚ) * m) ≤
      ((k * k / 4 : Nat) : ℚ) / ((k : ℚ) * m) := by
  apply div_le_div_of_nonneg_right
  · exact_mod_cast quadratic_bound k r h
  · positivity

#eval largestRemainder 4 2 [1, 1, 1, 1]
#eval largestRemainder 1 8 [0, 1, 0]
example : compositionCount 2 4 = 10 := by decide
example : midpoint 4 3 = 7 / 8 := by norm_num [midpoint]

#print axioms bumpPrefix_sum
#print axioms bumpEntries_sum
#print axioms bumpEntries_length
#print axioms largestRemainder_length
#print axioms largestRemainder_sum
#print axioms midpoint_error
#print axioms quadratic_bound
#print axioms quadratic_scaled
end TaskMemManuscript.SimplexQuantization
