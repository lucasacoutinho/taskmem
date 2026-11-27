import TaskMemManuscript.PrefixEntropy

namespace TaskMemManuscript.PrefixEntropyEndpoints
open TaskMemManuscript.StochasticRecall
open TaskMemManuscript.ConditionalEntropy
open TaskMemManuscript.PrefixEntropy
open scoped BigOperators

theorem prefixMass_distribution {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (k : ℕ) (hk : k ≤ t) :
    (∀ a, 0 ≤ prefixMass e k hk a) ∧ ∑ a, prefixMass e k hk a = 1 := by
  classical
  constructor
  · intro a
    unfold prefixMass
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro x _
      apply Finset.sum_nonneg
      intro s _
      split <;> simp_all [e.seed_nonneg]
    · positivity
  · simp only [prefixMass, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hone (x : Word t) :
        (∑ a : Word k × M, ∑ s : R,
          if takePrefix hk x = a.1 ∧ e.encode x s = a.2 then e.seedWeight s else 0) = 1 := by
      rw [Finset.sum_comm]
      have hs (s : R) :
          (∑ a : Word k × M,
            if takePrefix hk x = a.1 ∧ e.encode x s = a.2 then e.seedWeight s else 0) = e.seedWeight s := by
        simp [Fintype.sum_prod_type, ite_and, eq_comm]
      simp [hs, e.seed_total]
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [Word, Fintype.card_bool]

theorem start_upper {t n S : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (k : ℕ) (hk : k ≤ t)
    (hcard : Fintype.card M ≤ 2^S) :
    prefixEntropy e k hk ≤ ((k : ℝ) + (S : ℝ)) * Real.log 2 := by
  obtain ⟨hp, ht⟩ := prefixMass_distribution e k hk
  have hc : Fintype.card (Word k × M) ≤ 2^(k+S) := by
    simp only [Fintype.card_prod, Word, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, pow_add]
    exact Nat.mul_le_mul_left _ hcard
  have h := finiteEntropy_le_bit_capacity (prefixMass e k hk) hp ht (k+S) hc
  simpa [prefixEntropy, Nat.cast_add] using h

theorem full_mass_le {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (a : Word t × M) :
    prefixMass e t le_rfl a ≤ 1 / (2^t : ℝ) := by
  classical
  have hid (x : Word t) : takePrefix le_rfl x = x := by
    funext i
    rfl
  unfold prefixMass
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    (∑ x : Word t, ∑ s : R,
        if takePrefix le_rfl x = a.1 ∧ e.encode x s = a.2 then e.seedWeight s else 0)
        ≤ ∑ x : Word t, ∑ s : R, if x = a.1 then e.seedWeight s else 0 := by
          apply Finset.sum_le_sum
          intro x _
          apply Finset.sum_le_sum
          intro s _
          rw [hid]
          split_ifs <;> simp_all [e.seed_nonneg]
    _ = 1 := by simp [e.seed_total]

theorem end_lower {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) :
    (t : ℝ) * Real.log 2 ≤ prefixEntropy e t le_rfl := by
  classical
  obtain ⟨hp, ht⟩ := prefixMass_distribution e t le_rfl
  have hlog : Real.log (1 / (2^t : ℝ)) = -(t : ℝ) * Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_pow]
    ring
  have hpoint (a : Word t × M) :
      prefixMass e t le_rfl a * ((t : ℝ) * Real.log 2) ≤
        Real.negMulLog (prefixMass e t le_rfl a) := by
    by_cases hz : prefixMass e t le_rfl a = 0
    · simp [hz]
    · have hpos : 0 < prefixMass e t le_rfl a := lt_of_le_of_ne (hp a) (Ne.symm hz)
      have hl := Real.log_le_log hpos (full_mass_le e a)
      rw [hlog] at hl
      unfold Real.negMulLog
      nlinarith [mul_le_mul_of_nonneg_left hl (hp a)]
  calc
    (t : ℝ) * Real.log 2 = ∑ a : Word t × M,
        prefixMass e t le_rfl a * ((t : ℝ) * Real.log 2) := by
          rw [← Finset.sum_mul, ht, one_mul]
    _ ≤ ∑ a : Word t × M, Real.negMulLog (prefixMass e t le_rfl a) :=
      Finset.sum_le_sum (by intro a _; exact hpoint a)
    _ = prefixEntropy e t le_rfl := rfl

#print axioms full_mass_le
#print axioms end_lower
#print axioms prefixMass_distribution
#print axioms start_upper
end TaskMemManuscript.PrefixEntropyEndpoints
