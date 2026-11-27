import TaskMemManuscript.StationarySampling
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Finite-dimensional distributions of iid fair bits indexed relative to the target time. -/
namespace TaskMemManuscript.StationaryLaw
open MeasureTheory StochasticRecall
open scoped BigOperators

abbrev Path := ℤ → Bool

def past (n : ℕ) (x : Path) : Word n := fun i => x (-(i.val : ℤ))

def future (f : ℕ) (x : Path) : Word f := fun i => x ((i.val : ℤ) + 1)

/-- All past and future windows have the joint uniform Boolean law. -/
def UniformWindows (μ : Measure Path) : Prop :=
  ∀ (n f : ℕ) (g : Word n → Word f → ℝ),
    (∫ x, g (past n x) (future f x) ∂μ) =
      (∑ w : Word n, ∑ v : Word f, g w v) / (2^(n+f) : ℝ)

end TaskMemManuscript.StationaryLaw
