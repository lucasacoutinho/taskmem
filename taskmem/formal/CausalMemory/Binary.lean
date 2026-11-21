import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first element of a list is the most recent input. A drop of `j` elements
queries the state exactly `j` events ago. -/
namespace CausalMemory.Binary

def value (r : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: h => r * value r h + (if b then 1 - r else 0)

def Accurate {M : Type*} (r ε : ℝ) (D : ℕ)
    (encode : List Bool → M) (read : M → ℕ → ℝ) : Prop :=
  ∀ h j, j ≤ D → j ≤ h.length → |read (encode h) j - value r (h.drop j)| ≤ ε

theorem value_nonneg {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : List Bool) :
    0 ≤ value r h := by
  induction h with
  | nil => exact le_rfl
  | cons b h ih =>
    have := mul_nonneg hr ih
    cases b <;> simp [value] <;> linarith

theorem value_le_one {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : List Bool) :
    value r h ≤ 1 := by
  induction h with
  | nil => simp [value]
  | cons b h ih =>
    have := mul_le_mul_of_nonneg_left ih hr
    cases b <;> simp [value] <;> linarith

end CausalMemory.Binary
