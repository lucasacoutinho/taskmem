import TaskMemManuscript.ConditionalEntropy

/-! Joint entropy of the stored state and an input prefix under the actual encoder law. -/
namespace TaskMemManuscript.PrefixEntropy
open TaskMemManuscript.StochasticRecall
open TaskMemManuscript.ConditionalEntropy
open scoped BigOperators

def takePrefix {t k : ℕ} (hk : k ≤ t) (x : Word t) : Word k :=
  fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

noncomputable def prefixMass {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (k : ℕ) (hk : k ≤ t) (a : Word k × M) : ℝ := by
  classical
  exact (∑ x : Word t, ∑ s : R,
    if takePrefix hk x = a.1 ∧ e.encode x s = a.2 then e.seedWeight s else 0) / (2^t : ℝ)

noncomputable def prefixEntropy {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (k : ℕ) (hk : k ≤ t) : ℝ :=
  finiteEntropy (prefixMass e k hk)

noncomputable def bitEntropy {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) : ℝ :=
  (∑ x : Word t, ∑ s : R, e.seedWeight s *
    Real.binEntropy (conditionalError e i (e.encode x s) x)) / (2^t : ℝ)

end TaskMemManuscript.PrefixEntropy
