import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace TaskMemManuscript.SignedViews

open scoped BigOperators

abbrev Bag (α : Type) := α → ℤ

def add (a b : Bag α) : Bag α := fun x => a x + b x

def neg (a : Bag α) : Bag α := fun x => -a x

def select (p : α → Bool) (a : Bag α) : Bag α :=
  fun x => if p x then a x else 0

def project [Fintype α] [DecidableEq β] (f : α → β) (a : Bag α) : Bag β :=
  fun y => ∑ x, if f x = y then a x else 0

def join [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → β → Option γ) (a : Bag α) (b : Bag β) : Bag γ :=
  fun y => ∑ p : α × β, if f p.1 p.2 = some y then a p.1 * b p.2 else 0

theorem add_assoc (a b c : Bag α) : add (add a b) c = add a (add b c) := by
  funext x; exact Int.add_assoc _ _ _

theorem add_comm (a b : Bag α) : add a b = add b a := by
  funext x; exact Int.add_comm _ _

theorem add_zero (a : Bag α) : add a (fun _ => 0) = a := by
  funext x; exact Int.add_zero _

theorem add_neg (a : Bag α) : add a (neg a) = fun _ => 0 := by
  funext x; simp [add, neg]

theorem select_add (p : α → Bool) (a b : Bag α) :
    select p (add a b) = add (select p a) (select p b) := by
  funext x; simp [select, add]; split <;> simp_all

theorem project_add [Fintype α] [DecidableEq β] (f : α → β) (a b : Bag α) :
    project f (add a b) = add (project f a) (project f b) := by
  funext y
  simp only [project, add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split <;> simp_all

theorem join_add_left [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → β → Option γ) (a d : Bag α) (b : Bag β) :
    join f (add a d) b = add (join f a b) (join f d b) := by
  funext y
  simp only [join, add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp_all [add_mul]

theorem join_add_right [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → β → Option γ) (a : Bag α) (b d : Bag β) :
    join f a (add b d) = add (join f a b) (join f a d) := by
  funext y
  simp only [join, add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split <;> simp_all [mul_add]

def joinDelta [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → β → Option γ) (a da : Bag α) (b db : Bag β) : Bag γ :=
  add (add (join f da b) (join f a db)) (join f da db)

theorem join_incremental [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → β → Option γ) (a da : Bag α) (b db : Bag β) :
    join f (add a da) (add b db) = add (join f a b) (joinDelta f a da b db) := by
  rw [join_add_left, join_add_right, join_add_right]
  funext y
  simp only [add, joinDelta]
  ring

-- Two singleton changes require their product in the join delta.
#eval joinDelta (fun (_ : Fin 1) (_ : Fin 1) => some (0 : Fin 1))
  (fun _ => 2) (fun _ => -1) (fun _ => 3) (fun _ => 2) 0

#print axioms add_assoc
#print axioms add_comm
#print axioms add_zero
#print axioms add_neg
#print axioms select_add
#print axioms project_add
#print axioms join_add_left
#print axioms join_add_right
#print axioms join_incremental

end TaskMemManuscript.SignedViews
