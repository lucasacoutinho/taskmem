import Lean.Data.Json.FromToJson.Basic

namespace CausalMemory.TaskStatus

structure Candidate where
  position : Nat
  recorded : String
  visible : String
  deriving Lean.FromJson

def positions (xs : List Candidate) : List Nat :=
  (xs.filter (fun x => x.recorded == x.visible)).map Candidate.position

def latest (xs : List Candidate) : Option Nat := (positions xs).max?

theorem selected_iff {xs : List Candidate} {n : Nat} :
    latest xs = some n ↔ n ∈ positions xs ∧ ∀ k ∈ positions xs, k ≤ n :=
  List.max?_eq_some_iff

theorem no_check_iff (xs : List Candidate) : latest xs = none ↔ positions xs = [] :=
  List.max?_eq_none_iff

theorem eligible_iff {xs : List Candidate} {n : Nat} :
    n ∈ positions xs ↔ ∃ x ∈ xs, x.recorded = x.visible ∧ x.position = n := by
  simp [positions, and_assoc]

/-- Reopening or replaying rows in a different order preserves every possible selected position. -/
theorem replay_iff {xs ys : List Candidate}
    (same : ∀ k, k ∈ positions xs ↔ k ∈ positions ys) (n : Nat) :
    latest xs = some n ↔ latest ys = some n := by
  simp only [selected_iff, same]

end CausalMemory.TaskStatus
