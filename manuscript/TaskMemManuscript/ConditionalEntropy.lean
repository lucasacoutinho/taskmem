import TaskMemManuscript.StochasticRecall
import Mathlib.Analysis.Convex.Jensen

/-! Finite entropy estimates, in natural logarithm units. -/
namespace TaskMemManuscript.ConditionalEntropy

open scoped BigOperators

/-- Shannon entropy of a finite mass function, in nats. -/
noncomputable def finiteEntropy {A : Type*} [Fintype A] (p : A → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a)

/-- A finite probability distribution carries at most the logarithm of its
alphabet size.  No independence or encoder assumptions are required. -/
theorem finiteEntropy_le_log_card {A : Type*} [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) :
    finiteEntropy p ≤ Real.log (Fintype.card A) := by
  classical
  have hc : 0 < (Fintype.card A : ℝ) := by
    by_contra h
    have hz : Fintype.card A = 0 := by exact_mod_cast (le_antisymm (not_lt.mp h) (Nat.cast_nonneg _))
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp hz
    simp at ht
  have hw : ∑ _a : A, (Fintype.card A : ℝ)⁻¹ = 1 := by
    simp [hc.ne']
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := fun _ : A => (Fintype.card A : ℝ)⁻¹)
    (p := p) (by intros; positivity) (by simpa using hw)
    (by intro a _; exact hp a)
  simp only [smul_eq_mul] at hj
  have havg : (∑ a : A, (Fintype.card A : ℝ)⁻¹ * p a) =
      (Fintype.card A : ℝ)⁻¹ := by rw [← Finset.mul_sum, ht, mul_one]
  rw [havg] at hj
  have hval : Real.negMulLog ((Fintype.card A : ℝ)⁻¹) =
      (Fintype.card A : ℝ)⁻¹ * Real.log (Fintype.card A) := by
    simp [Real.negMulLog, Real.log_inv]
  rw [hval, ← Finset.mul_sum] at hj
  unfold finiteEntropy
  exact le_of_mul_le_mul_left hj (inv_pos.mpr hc)

/-- Jensen and monotonicity turn a lower bound on average binary entropy into
an average error bound. The weights may describe any finite posterior law. -/
theorem posterior_error_of_entropy {A : Type*} [Fintype A]
    (w q : A → ℝ) (hw : ∀ a, 0 ≤ w a) (hwt : ∑ a, w a = 1)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∀ a, q a ≤ 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2)
    (hentropy : Real.binEntropy p ≤ ∑ a, w a * Real.binEntropy (q a)) :
    p ≤ ∑ a, w a * min (q a) (1-q a) := by
  classical
  let e : A → ℝ := fun a => min (q a) (1-q a)
  have he0 : ∀ a, 0 ≤ e a := by intro a; exact le_min (hq0 a) (by linarith [hq1 a])
  have he1 : ∀ a, e a ≤ 1/2 := by
    intro a
    dsimp [e]
    by_cases h : q a ≤ 1/2
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have heentropy : ∀ a, Real.binEntropy (e a) = Real.binEntropy (q a) := by
    intro a
    dsimp [e]
    rcases le_total (q a) (1-q a) with h | h
    · simp [min_eq_left h]
    · simp [min_eq_right h]
  have hj := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    (t := Finset.univ) (w := w) (p := e)
    (by intros; exact hw _) (by simpa using hwt)
    (by intro a _; exact ⟨he0 a, by linarith [he1 a]⟩)
  simp only [smul_eq_mul, heentropy] at hj
  have havg0 : 0 ≤ ∑ a, w a * e a := Finset.sum_nonneg (by intro a _; exact mul_nonneg (hw a) (he0 a))
  have havg1 : (∑ a, w a * e a) ≤ 1/2 := by
    calc
      _ ≤ ∑ a, w a * (1/2) := Finset.sum_le_sum (by intro a _; exact mul_le_mul_of_nonneg_left (he1 a) (hw a))
      _ = 1/2 := by rw [← Finset.sum_mul, hwt, one_mul]
  have hh : Real.binEntropy p ≤ Real.binEntropy (∑ a, w a * e a) := hentropy.trans hj
  by_contra h
  have hlt : (∑ a, w a * e a) < p := lt_of_not_ge h
  have hstrict := Real.binEntropy_strictMonoOn
    ⟨havg0, by simpa using havg1⟩ ⟨hp0, by simpa using hp1⟩ hlt
  linarith

/-- A memory with at most `2^S` states has entropy at most `S` bits,
expressed here in nats. This holds for every output distribution, including
those induced by randomized encoders. -/
theorem finiteEntropy_le_bit_capacity {A : Type*} [Fintype A]
    (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (S : ℕ) (hcard : Fintype.card A ≤ 2^S) :
    finiteEntropy p ≤ (S : ℝ) * Real.log 2 := by
  have hc : 0 < (Fintype.card A : ℝ) := by
    classical
    by_contra h
    have hz : Fintype.card A = 0 := by exact_mod_cast (le_antisymm (not_lt.mp h) (Nat.cast_nonneg _))
    have : IsEmpty A := Fintype.card_eq_zero_iff.mp hz
    simp at ht
  calc
    finiteEntropy p ≤ Real.log (Fintype.card A) := finiteEntropy_le_log_card p hp ht
    _ ≤ Real.log ((2 : ℝ)^S) := Real.log_le_log hc (by exact_mod_cast hcard)
    _ = (S : ℝ) * Real.log 2 := Real.log_pow _ _

/-- The weighted squared loss for two possible target states dominates half
of the actual Bayes bit error times their squared separation. Zero-mass
cells are included. -/
theorem two_point_mse_ge_posterior_error (a b z0 z1 estimate : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b) * min (b/(a+b)) (1-b/(a+b)) / 2 * (z1-z0)^2 ≤
      a*(z0-estimate)^2+b*(z1-estimate)^2 := by
  by_cases h : a+b = 0
  · have hza : a = 0 := by linarith
    have hzb : b = 0 := by linarith
    simp [hza, hzb]
  · have ht : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    have hq0 : 0 ≤ b/(a+b) := div_nonneg hb (le_of_lt ht)
    have hq1 : b/(a+b) ≤ 1 := (div_le_one ht).2 (by linarith)
    have hv := StochasticRecall.binary_variance_ge_half_error (b/(a+b)) hq0 hq1
    have hm := StochasticRecall.two_point_mmse a b z0 z1 estimate ht
    have heq : (a+b) * (b/(a+b) * (1-b/(a+b))) = a*b/(a+b) := by
      field_simp
      ring
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (le_of_lt ht)) (sq_nonneg (z1-z0))
    rw [heq] at hmul
    nlinarith

/-- The existing experiment's cell masses are nonnegative, including cells
with zero probability. -/
theorem cellMass_nonneg {t n : ℕ} {R M : Type*} [Fintype R]
    (e : StochasticRecall.RealExperiment t n R M) (i : Fin t) (m : M)
    (history : StochasticRecall.Word t) (b : Bool) :
    0 ≤ StochasticRecall.cellMass e i m history b := by
  classical
  unfold StochasticRecall.cellMass
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro x _
    apply Finset.sum_nonneg
    intro seed _
    split <;> simp_all [e.seed_nonneg]
  · positivity

/-- Unconditional encoder-output mass. Source words are uniform and the
independent seed is averaged out, so it is not an additional decoder input. -/
noncomputable def memoryMass {t n : ℕ} {R M : Type*} [Fintype R]
    (e : StochasticRecall.RealExperiment t n R M) (m : M) : ℝ := by
  classical
  exact (∑ x : StochasticRecall.Word t, ∑ seed : R,
    if e.encode x seed = m then e.seedWeight seed else 0) / (2^t : ℝ)

/-- The encoder-output law is a probability distribution. -/
theorem memoryMass_distribution {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : StochasticRecall.RealExperiment t n R M) :
    (∀ m, 0 ≤ memoryMass e m) ∧ ∑ m, memoryMass e m = 1 := by
  classical
  constructor
  · intro m
    unfold memoryMass
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro x _
      apply Finset.sum_nonneg
      intro seed _
      split <;> simp_all [e.seed_nonneg]
    · positivity
  · simp only [memoryMass, ← Finset.sum_div]
    rw [Finset.sum_comm]
    have hone (x : StochasticRecall.Word t) :
        (∑ m : M, ∑ seed : R,
          if e.encode x seed = m then e.seedWeight seed else 0) = 1 := by
      rw [Finset.sum_comm]
      simp [e.seed_total]
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [StochasticRecall.Word, Fintype.card_bool]

/-- The actual randomized encoder output obeys the S-bit entropy cap. -/
theorem memory_entropy_le_bit_capacity {t n S : ℕ} {R M : Type*}
    [Fintype R] [Fintype M] (e : StochasticRecall.RealExperiment t n R M)
    (hcard : Fintype.card M ≤ 2^S) :
    finiteEntropy (memoryMass e) ≤ (S : ℝ) * Real.log 2 := by
  obtain ⟨hn, ht⟩ := memoryMass_distribution e
  exact finiteEntropy_le_bit_capacity (memoryMass e) hn ht S hcard

/-- Jensen's posterior conclusion instantiated at the experiment's actual
conditional errors. The remaining entropy premise is the chain-rule step. -/
theorem cell_error_of_entropy {t n : ℕ} {R M A : Type*} [Fintype R] [Fintype A]
    (e : StochasticRecall.RealExperiment t n R M) (i : A → Fin t)
    (m : A → M) (history : A → StochasticRecall.Word t) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hwt : ∑ a, w a = 1)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2)
    (hentropy : Real.binEntropy p ≤ ∑ a, w a * Real.binEntropy
      (StochasticRecall.conditionalError e (i a) (m a) (history a))) :
    p ≤ ∑ a, w a * StochasticRecall.conditionalError e (i a) (m a) (history a) := by
  let q : A → ℝ := fun a =>
    let a0 := StochasticRecall.cellMass e (i a) (m a) (history a) false
    let a1 := StochasticRecall.cellMass e (i a) (m a) (history a) true
    a1 / (a0+a1)
  have hq0 : ∀ a, 0 ≤ q a := by
    intro a
    apply div_nonneg (cellMass_nonneg e _ _ _ true)
    exact add_nonneg (cellMass_nonneg e _ _ _ false) (cellMass_nonneg e _ _ _ true)
  have hq1 : ∀ a, q a ≤ 1 := by
    intro a
    dsimp [q]
    have h0 := cellMass_nonneg e (i a) (m a) (history a) false
    have h1 := cellMass_nonneg e (i a) (m a) (history a) true
    by_cases ht : StochasticRecall.cellMass e (i a) (m a) (history a) false +
        StochasticRecall.cellMass e (i a) (m a) (history a) true = 0
    · simp [ht]
    · apply (div_le_one (lt_of_le_of_ne (add_nonneg h0 h1) (Ne.symm ht))).2
      linarith
  have he : ∀ a, min (q a) (1-q a) =
      StochasticRecall.conditionalError e (i a) (m a) (history a) := by
    intro a
    rfl
  have hh : Real.binEntropy p ≤ ∑ a, w a * Real.binEntropy (q a) := by
    convert hentropy using 1
    apply Finset.sum_congr rfl
    intro a _
    rw [← he a]
    by_cases h : q a ≤ 1-q a
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h), Real.binEntropy_one_sub]
  simpa only [he] using posterior_error_of_entropy w q hw hwt hq0 hq1 p hp0 hp1 hh

/-- The experiment's actual source, seed, and age sampling weights. -/
noncomputable def sampleWeight {t n : ℕ} {R M : Type*} [Fintype R]
    (e : StochasticRecall.RealExperiment t n R M)
    (a : Fin n × StochasticRecall.Word t × R) : ℝ :=
  e.seedWeight a.2.2 / (2^t : ℝ) / n

theorem sampleWeight_distribution {t n : ℕ} {R M : Type*} [Fintype R]
    (e : StochasticRecall.RealExperiment t n R M) (hn : 0 < n) :
    (∀ a, 0 ≤ sampleWeight e a) ∧ ∑ a, sampleWeight e a = 1 := by
  classical
  constructor
  · intro a
    exact div_nonneg (div_nonneg (e.seed_nonneg _) (by positivity)) (by positivity)
  · simp only [sampleWeight, Fintype.sum_prod_type, ← Finset.sum_div, e.seed_total]
    simp [StochasticRecall.Word, Fintype.card_bool, Nat.ne_of_gt hn]

/-- The conditional-entropy-to-error step for the exact age/source/seed
sampling law in `meanConditionalError`. The premise is the window entropy bound proved in EntropyWindowConverse. -/
theorem meanConditionalError_of_entropy {t n : ℕ} {R M : Type*}
    [Fintype R] (e : StochasticRecall.RealExperiment t n R M)
    (hn : n ≤ t) (hn0 : 0 < n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2)
    (hentropy : Real.binEntropy p ≤
      ∑ a : Fin n × StochasticRecall.Word t × R, sampleWeight e a *
        Real.binEntropy (StochasticRecall.conditionalError e
          (StochasticRecall.targetInputIndex hn a.1) (e.encode a.2.1 a.2.2) a.2.1)) :
    p ≤ StochasticRecall.meanConditionalError e hn := by
  classical
  obtain ⟨hw, hwt⟩ := sampleWeight_distribution e hn0
  have h := cell_error_of_entropy e
    (fun a : Fin n × StochasticRecall.Word t × R => StochasticRecall.targetInputIndex hn a.1)
    (fun a => e.encode a.2.1 a.2.2) (fun a => a.2.1) (sampleWeight e)
    hw hwt p hp0 hp1 hentropy
  convert h using 1
  simp only [StochasticRecall.meanConditionalError, sampleWeight, Fintype.sum_prod_type,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro seed _
  ring

/-- The scalar bound applies directly to the existing posterior definition;
no hypothesis assumes that the conditional error is a Bayes error. -/
theorem cell_mse_ge_conditionalError {t n : ℕ} {R M : Type*} [Fintype R]
    (e : StochasticRecall.RealExperiment t n R M) (i : Fin t) (m : M)
    (history : StochasticRecall.Word t) (z0 z1 estimate : ℝ) :
    (StochasticRecall.cellMass e i m history false +
      StochasticRecall.cellMass e i m history true) *
      StochasticRecall.conditionalError e i m history / 2 * (z1-z0)^2 ≤
      StochasticRecall.cellMass e i m history false * (z0-estimate)^2 +
      StochasticRecall.cellMass e i m history true * (z1-estimate)^2 := by
  exact two_point_mse_ge_posterior_error _ _ _ _ _
    (cellMass_nonneg e i m history false) (cellMass_nonneg e i m history true)

#print axioms finiteEntropy_le_log_card
#print axioms finiteEntropy_le_bit_capacity
#print axioms posterior_error_of_entropy
#print axioms two_point_mse_ge_posterior_error
#print axioms memory_entropy_le_bit_capacity
#print axioms cell_error_of_entropy
#print axioms meanConditionalError_of_entropy
#print axioms cell_mse_ge_conditionalError
end TaskMemManuscript.ConditionalEntropy
