import CausalMemory.Binary
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! A clockless six-state machine. Histories are newest first, as in Binary.value.
The age tables are the hulls of the one- and two-step predecessors. -/
namespace TaskMemManuscript.SixState

abbrev State := Fin 6

def step (s : State) (b : Bool) : State :=
  if b then
    if s.val = 0 then 1 else if s.val = 1 then 2 else
    if s.val = 2 then 4 else if s.val = 3 then 4 else
    if s.val = 4 then 4 else 1
  else
    if s.val = 0 then 0 else if s.val = 1 then 0 else
    if s.val = 2 then 3 else if s.val = 3 then 5 else
    if s.val = 4 then 3 else 0

def encode : List Bool → State
  | [] => 0
  | b :: h => step (encode h) b

def lowerQ (j : ℕ) (s : State) : ℚ :=
  if j = 0 then
    if s.val = 0 then 0 else if s.val = 1 then 3/4 else
    if s.val = 2 then 15/16 else if s.val = 3 then 1/5 else
    if s.val = 4 then 4/5 else 1/20
  else if j = 1 then
    if s.val = 0 then 0 else if s.val = 1 then 0 else
    if s.val = 2 then 3/4 else if s.val = 3 then 4/5 else
    if s.val = 4 then 1/5 else 1/5
  else
    if s.val = 0 then 0 else if s.val = 1 then 0 else
    if s.val = 2 then 0 else if s.val = 3 then 1/5 else
    if s.val = 4 then 1/5 else 4/5

def upperQ (j : ℕ) (s : State) : ℚ :=
  if j = 0 then
    if s.val = 0 then 1/5 else if s.val = 1 then 4/5 else
    if s.val = 2 then 19/20 else if s.val = 3 then 1/4 else
    if s.val = 4 then 1 else 1/16
  else if j = 1 then
    if s.val = 0 then 4/5 else if s.val = 1 then 1/5 else
    if s.val = 2 then 4/5 else if s.val = 3 then 1 else
    if s.val = 4 then 1 else 1/4
  else
    if s.val = 0 then 4/5 else if s.val = 1 then 4/5 else
    if s.val = 2 then 1/5 else if s.val = 3 then 1 else
    if s.val = 4 then 1 else 1

noncomputable def lower (j : ℕ) (s : State) : ℝ := lowerQ j s
noncomputable def upper (j : ℕ) (s : State) : ℝ := upperQ j s
def read (s : State) (j : ℕ) : ℚ := (lowerQ j s + upperQ j s) / 2

def InHull (j : ℕ) (s : State) (x : ℝ) : Prop := lower j s ≤ x ∧ x ≤ upper j s

theorem startup : InHull 0 0 0 := by norm_num [InHull, lower, upper, lowerQ, upperQ]

theorem step_invariant (s : State) (b : Bool) (x : ℝ)
    (hx : InHull 0 s x) : InHull 0 (step s b) ((1/4 : ℝ) * x + if b then 3/4 else 0) := by
  fin_cases s <;> cases b <;> norm_num [InHull, lower, upper, lowerQ, upperQ, step] at * <;> constructor <;> linarith

theorem invariant (h : List Bool) : InHull 0 (encode h) (CausalMemory.Binary.value (1/4) h) := by
  induction h with
  | nil => exact startup
  | cons b h ih =>
    have hs := step_invariant (encode h) b _ ih
    cases b <;> norm_num [encode, CausalMemory.Binary.value] at hs ⊢ <;> exact hs

theorem predecessor_one (s : State) (b : Bool) (x : ℝ) (hx : InHull 0 s x) :
    InHull 1 (step s b) x := by
  fin_cases s <;> cases b <;> norm_num [InHull, lower, upper, lowerQ, upperQ, step] at * <;> constructor <;> linarith

theorem predecessor_two (s : State) (b c : Bool) (x : ℝ) (hx : InHull 0 s x) :
    InHull 2 (step (step s b) c) x := by
  fin_cases s <;> cases b <;> cases c <;> norm_num [InHull, lower, upper, lowerQ, upperQ, step] at * <;> constructor <;> linarith

theorem age_hull (h : List Bool) (j : ℕ) (hj : j ≤ 2) (hlen : j ≤ h.length) :
    InHull j (encode h) (CausalMemory.Binary.value (1/4) (h.drop j)) := by
  interval_cases j
  · simpa using invariant h
  · cases h with
    | nil => simp at hlen
    | cons b h => simpa [encode] using predecessor_one (encode h) b _ (invariant h)
  · cases h with
    | nil => simp at hlen
    | cons b h =>
      cases h with
      | nil => simp at hlen
      | cons c h => simpa [encode] using predecessor_two (encode h) c b _ (invariant h)

theorem diameter (j : ℕ) (s : State) (hj : j ≤ 2) :
    upper j s - lower j s ≤ (4/5 : ℝ) := by
  interval_cases j <;> fin_cases s <;> norm_num [lower, upper, lowerQ, upperQ]

theorem hull_width_attained : upper 1 0 - lower 1 0 = (4/5 : ℝ) := by
  norm_num [lower, upper, lowerQ, upperQ]

theorem history_diameter (h h' : List Bool) (j : ℕ) (hj : j ≤ 2)
    (hlen : j ≤ h.length) (hlen' : j ≤ h'.length) (same : encode h = encode h') :
    |CausalMemory.Binary.value (1/4) (h.drop j) -
      CausalMemory.Binary.value (1/4) (h'.drop j)| ≤ (4/5 : ℝ) := by
  have a := age_hull h j hj hlen
  have b := age_hull h' j hj hlen'
  rw [← same] at b
  have d := diameter j (encode h) hj
  dsimp [InHull] at a b
  rw [abs_le]
  constructor <;> linarith

theorem sharp_accuracy : CausalMemory.Binary.Accurate (1/4) (2/5) 2 encode (fun s j => (read s j : ℝ)) := by
  intro h j hj hlen
  have hh := age_hull h j hj hlen
  have hd := diameter j (encode h) hj
  rw [abs_le]
  dsimp [InHull] at hh
  dsimp [lower, upper] at hh hd
  simp only [read, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  constructor <;> linarith

theorem sharp_error_attained :
    |(read (encode [false]) 1 : ℝ) - CausalMemory.Binary.value (1/4) ([false].drop 1)| = (2/5 : ℝ) := by
  norm_num [encode, step, read, lowerQ, upperQ, CausalMemory.Binary.value]

theorem accurate : CausalMemory.Binary.Accurate (1/4) (13/32) 2 encode (fun s j => (read s j : ℝ)) := by
  intro h j hj hlen
  exact (sharp_accuracy h j hj hlen).trans (by norm_num)

#print axioms startup
#print axioms step_invariant
#print axioms invariant
#print axioms predecessor_one
#print axioms predecessor_two
#print axioms age_hull
#print axioms diameter
#print axioms hull_width_attained
#print axioms history_diameter
#print axioms accurate

end TaskMemManuscript.SixState
