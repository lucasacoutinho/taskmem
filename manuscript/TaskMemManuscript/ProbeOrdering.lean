import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TaskMemManuscript.ProbeOrdering

/- Independent pass events make the probability of reaching each probe the
product of the preceding pass probabilities. Costs are measured per probe. -/
structure Probe where
  cost : ℚ
  pass : ℚ
  deriving DecidableEq

def Valid (a : Probe) : Prop := 0 < a.cost ∧ 0 ≤ a.pass ∧ a.pass ≤ 1

def Before (a b : Probe) : Prop := a.cost * (1 - b.pass) ≤ b.cost * (1 - a.pass)

def work : List Probe → ℚ
  | [] => 0
  | a :: rest => a.cost + a.pass * work rest

/-- The requested specification is the minimum among all permutations. -/
def Optimal (xs : List Probe) : Prop :=
  ∀ ys, xs.Perm ys → work xs ≤ work ys

/-- An adjacent ordered pair cannot cost more than its reversal. -/
theorem adjacent_swap (a b : Probe) (tail : List Probe) (h : Before a b) :
    work (a :: b :: tail) ≤ work (b :: a :: tail) := by
  simp only [work, Before] at *
  nlinarith

/-- The same swap remains favorable after any nonnegative-probability prefix. -/
theorem adjacent_swap_context (a b : Probe) (front tail : List Probe)
    (hp : ∀ x ∈ front, 0 ≤ x.pass) (h : Before a b) :
    work (front ++ a :: b :: tail) ≤ work (front ++ b :: a :: tail) := by
  induction front with
  | nil => simpa using adjacent_swap a b tail h
  | cons x xs ih =>
    have hx : 0 ≤ x.pass := hp x (by simp)
    have ht := ih (by intro y hy; exact hp y (by simp [hy]))
    simp only [List.cons_append, work]
    simpa [add_comm] using add_le_add_left (mul_le_mul_of_nonneg_left ht hx) x.cost

/-- Moving an ordered probe across a prefix cannot increase expected work. -/
theorem move_front (a : Probe) (front tail : List Probe)
    (hp : ∀ b ∈ front, 0 ≤ b.pass)
    (ha : ∀ b ∈ front, Before a b) :
    work (a :: (front ++ tail)) ≤ work (front ++ a :: tail) := by
  induction front with
  | nil => simp
  | cons b bs ih =>
    have hb : 0 ≤ b.pass := hp b (by simp)
    have hrel : Before a b := ha b (by simp)
    have hrec := ih (by intro x hx; exact hp x (by simp [hx]))
      (by intro x hx; exact ha x (by simp [hx]))
    have hswap := adjacent_swap a b (bs ++ tail) hrel
    simp only [List.cons_append, work] at hrec hswap ⊢
    nlinarith

/-- Every pairwise Smith-ordered list minimizes work over all permutations. -/
theorem sorted_optimal (xs : List Probe)
    (valid : ∀ a ∈ xs, Valid a) (sorted : xs.Pairwise Before) : Optimal xs := by
  induction xs with
  | nil =>
    intro ys perm
    have : ys = [] := List.perm_nil.mp perm.symm
    simp [this]
  | cons a rest ih =>
    intro ys perm
    have mem : a ∈ ys := perm.mem_iff.mp (by simp)
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp mem
    have p : rest.Perm (pre ++ post) := by
      have pm : (pre ++ a :: post).Perm (a :: (pre ++ post)) := List.perm_middle
      exact (perm.trans pm).cons_inv
    have hv : ∀ x ∈ rest, Valid x := by
      intro x hx
      exact valid x (by simp [hx])
    have hsorted : rest.Pairwise Before := (List.pairwise_cons.mp sorted).2
    have hpre : ∀ x ∈ pre, x ∈ rest ∨ x = a := by
      intro x hx
      have hm : x ∈ a :: rest := perm.mem_iff.mpr (by simp [hx])
      simpa [eq_comm, or_comm] using hm
    have hp : ∀ x ∈ pre, 0 ≤ x.pass := by
      intro x hx
      have hm : x ∈ a :: rest := perm.mem_iff.mpr (by simp [hx])
      exact (valid x hm).2.1
    have hr : ∀ x ∈ pre, Before a x := by
      intro x hx
      rcases hpre x hx with hx | rfl
      · exact (List.pairwise_cons.mp sorted).1 x hx
      · simp [Before]
    have hi := ih hv hsorted (pre ++ post) p
    have hm := move_front a pre post hp hr
    have ha : 0 ≤ a.pass := (valid a (by simp)).2.1
    simp only [work] at hi hm ⊢
    nlinarith

def ratio (a : Probe) : ℚ := a.cost / (1 - a.pass)

def RatioBefore (a b : Probe) : Prop := ratio a ≤ ratio b

instance : DecidableRel RatioBefore := fun _ _ => inferInstanceAs (Decidable (_ ≤ _))
instance : Std.Total RatioBefore := ⟨fun a b => le_total (ratio a) (ratio b)⟩
instance : IsTrans Probe RatioBefore := ⟨fun _ _ _ => le_trans⟩

def plan (xs : List Probe) : List Probe := xs.insertionSort RatioBefore

theorem plan_optimal (xs : List Probe)
    (valid : ∀ a ∈ xs, Valid a) (finite : ∀ a ∈ xs, a.pass < 1) :
    (plan xs).Perm xs ∧ Optimal (plan xs) := by
  have perm : (plan xs).Perm xs := List.perm_insertionSort RatioBefore xs
  have hv : ∀ a ∈ plan xs, Valid a := by
    intro a ha
    exact valid a (perm.mem_iff.mp ha)
  have hs : (plan xs).Pairwise Before := by
    apply List.Pairwise.imp_of_mem _ (List.pairwise_insertionSort RatioBefore xs)
    intro a b ha hb hab
    have ap : 0 < 1 - a.pass := sub_pos.mpr (finite a (perm.mem_iff.mp ha))
    have bp : 0 < 1 - b.pass := sub_pos.mpr (finite b (perm.mem_iff.mp hb))
    exact (div_le_div_iff₀ ap bp).mp hab
  exact ⟨perm, sorted_optimal (plan xs) hv hs⟩

#print axioms plan_optimal
#print axioms adjacent_swap
#print axioms adjacent_swap_context
#print axioms move_front
#print axioms sorted_optimal
end TaskMemManuscript.ProbeOrdering
