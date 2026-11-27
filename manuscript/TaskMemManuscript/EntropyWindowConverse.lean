import TaskMemManuscript.PrefixEntropyEndpoints
import TaskMemManuscript.PrefixEntropyIncrement

namespace TaskMemManuscript.EntropyWindowConverse
open scoped BigOperators
open TaskMemManuscript.StochasticRecall TaskMemManuscript.PrefixEntropy TaskMemManuscript.ConditionalEntropy

/-- Reverse ages enumerate the final `n` increments exactly. -/
theorem reverse_telescope (H : ℕ → ℝ) (t n : ℕ) (hn : n ≤ t) :
    (∑ j : Fin n, (H (t - j.val) - H (t - 1 - j.val))) = H t - H (t-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hnt : n ≤ t := by omega
    have h := ih hnt
    simp only [Fin.val_castSucc, Fin.val_last] at *
    rw [h]
    have h2 : t - 1 - n = t - (n+1) := by omega
    rw [h2]
    ring

/-- The final window of bit entropies telescopes to its endpoint difference. -/
theorem window_telescope {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (hn : n ≤ t)
    (step : ∀ i : Fin t, bitEntropy e i =
      prefixEntropy e (i.val+1) i.isLt - prefixEntropy e i.val i.isLt.le) :
    (∑ j : Fin n, bitEntropy e (targetInputIndex hn j)) =
      prefixEntropy e t le_rfl - prefixEntropy e (t-n) (Nat.sub_le ..) := by
  let H : ℕ → ℝ := fun k => if hk : k ≤ t then prefixEntropy e k hk else 0
  have hh := reverse_telescope H t n hn
  have hh' : (∑ j : Fin n, bitEntropy e (targetInputIndex hn j)) =
      (∑ j : Fin n, (H (t - j.val) - H (t - 1 - j.val))) := by
    apply Finset.sum_congr rfl
    intro j _
    have hj := j.isLt
    have hidx : (targetInputIndex hn j).val + 1 = t - j.val := by
      simp only [targetInputIndex]; omega
    rw [step]
    simp only [H, ← hidx, targetInputIndex,
      dite_eq_left (show t - 1 - j.val + 1 ≤ t by omega),
      dite_eq_left (show t - 1 - j.val ≤ t by omega)]
  rw [hh', hh]
  simp [H]

/-- Each averaged conditional binary entropy is nonnegative. -/
theorem bitEntropy_nonneg {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) : 0 ≤ bitEntropy e i := by
  classical
  unfold bitEntropy
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro s _
  apply mul_nonneg (e.seed_nonneg s)
  let a := cellMass e i (e.encode x s) x false
  let b := cellMass e i (e.encode x s) x true
  have ha : 0 ≤ a := cellMass_nonneg e i _ _ false
  have hb : 0 ≤ b := cellMass_nonneg e i _ _ true
  have hq0 : 0 ≤ b/(a+b) := div_nonneg hb (add_nonneg ha hb)
  have hq1 : b/(a+b) ≤ 1 := by
    by_cases h : a+b = 0
    · simp [h]
    · apply (div_le_one (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h))).2
      linarith
  apply Real.binEntropy_nonneg
  · exact le_min hq0 (by linarith)
  · exact (min_le_left _ _).trans hq1

/-- The window average equals the actual age, source, and seed weighted entropy. -/
theorem average_eq_sample {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (hn : n ≤ t) :
    (∑ j : Fin n, bitEntropy e (targetInputIndex hn j)) / n =
      ∑ a : Fin n × Word t × R, sampleWeight e a *
        Real.binEntropy (conditionalError e (targetInputIndex hn a.1)
          (e.encode a.2.1 a.2.2) a.2.1) := by
  classical
  simp only [bitEntropy, sampleWeight, Fintype.sum_prod_type, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- The endpoint bounds and increment identity imply the clipped entropy bound. -/
theorem window_average_lower {t n S : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (hn : n ≤ t) (hpos : 0 < n)
    (endpoint1 : (t : ℝ)*Real.log 2 ≤ prefixEntropy e t le_rfl)
    (endpoint2 : prefixEntropy e (t-n) (Nat.sub_le ..) ≤
      (((t-n : ℕ) : ℝ)+(S : ℝ))*Real.log 2)
    (step : ∀ i : Fin t, bitEntropy e i =
      prefixEntropy e (i.val+1) i.isLt - prefixEntropy e i.val i.isLt.le) :
    max 0 (1 - (S : ℝ)/n) * Real.log 2 ≤
      (∑ j : Fin n, bitEntropy e (targetInputIndex hn j)) / n := by
  have hlog : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hnn : (0 : ℝ) < n := by exact_mod_cast hpos
  have ht := window_telescope e hn step
  have hsum : ((n : ℝ) - S) * Real.log 2 ≤
      ∑ j : Fin n, bitEntropy e (targetInputIndex hn j) := by
    rw [ht, Nat.cast_sub hn] at *
    nlinarith
  have hz : 0 ≤ (∑ j : Fin n, bitEntropy e (targetInputIndex hn j)) / n :=
    div_nonneg (Finset.sum_nonneg (by intro j _; exact bitEntropy_nonneg e _)) (le_of_lt hnn)
  have hp : (1 - (S : ℝ)/n) * Real.log 2 ≤
      (∑ j : Fin n, bitEntropy e (targetInputIndex hn j)) / n := by
    apply (le_div_iff₀ hnn).2
    have heq : (1 - (S : ℝ)/n) * Real.log 2 * n = ((n : ℝ) - S) * Real.log 2 := by
      field_simp
    rw [heq]
    exact hsum
  rw [max_mul_of_nonneg _ _ hlog]
  exact max_le (by simpa using hz) hp

/-- The capacity of the finite memory bounds mean posterior bit error. -/
theorem window_converse {t n S : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (hn : n ≤ t) (hpos : 0 < n)
    (hcard : Fintype.card M ≤ 2^S)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2)
    (hp : Real.binEntropy p = max 0 (1 - (S : ℝ)/n) * Real.log 2) :
    p ≤ meanConditionalError e hn := by
  apply meanConditionalError_of_entropy e hn hpos p hp0 hp1
  rw [hp, ← average_eq_sample e hn]
  exact window_average_lower e hn hpos (PrefixEntropyEndpoints.end_lower e)
    (PrefixEntropyEndpoints.start_upper e (t-n) (Nat.sub_le ..) hcard)
    (PrefixEntropyIncrement.bit_increment e)

/-- Uniform-age risk for the finite iid source and any finite randomized encoder. -/
theorem uniform_age_mse_converse : ConverseObligation := by
  apply StochasticConverseRisk.converse_of_conditionalEntropy
  intro t n S R M _ _ e hn p hpos hcard hp0 hp1 hp
  exact window_converse e hn hpos hcard p hp0 hp1 hp

#print axioms reverse_telescope
#print axioms window_telescope
#print axioms bitEntropy_nonneg
#print axioms average_eq_sample
#print axioms window_average_lower
#print axioms window_converse
#print axioms uniform_age_mse_converse
end TaskMemManuscript.EntropyWindowConverse
