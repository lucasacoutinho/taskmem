import TaskMemManuscript.ConditionalEntropy

/-! Risk partition for the finite stochastic recall model.

The source is uniform over finite binary words, ages are independent and
uniform, and encoder randomness is a finite independent seed. The reader sees
only the encoded memory and age. The encoder can depend on the entire word,
so the bound also applies to this broader, noncausal class. `realState` has
zero initial state. No decoder optimality or risk-partition equality is assumed.
EntropyWindowConverse supplies the finite conditional-entropy inequality.
-/
namespace TaskMemManuscript.StochasticConverseRisk
open scoped BigOperators
open StochasticRecall

noncomputable def histPrefix {t : ℕ} (i : Fin t) (x : Word t) : Fin i.val → Bool :=
  fun k => x ⟨k.val, lt_trans k.isLt i.isLt⟩

noncomputable def wordAt {t : ℕ} (i : Fin t) (h : Fin i.val → Bool) (b : Bool) : Word t :=
  fun k => if hk : k.val < i.val then h ⟨k.val, hk⟩ else if k = i then b else false

lemma prefix_wordAt {t : ℕ} (i : Fin t) (h : Fin i.val → Bool) (b : Bool) :
    histPrefix i (wordAt i h b) = h := by
  funext k
  simp [histPrefix, wordAt, k.isLt]

lemma wordAt_bit {t : ℕ} (i : Fin t) (h : Fin i.val → Bool) (b : Bool) :
    wordAt i h b i = b := by simp [wordAt]

lemma prefix_eq_iff {t : ℕ} (i : Fin t) (x y : Word t) :
    histPrefix i x = histPrefix i y ↔ ∀ k : Fin t, k.val < i.val → x k = y k := by
  constructor
  · intro h k hk
    have := congrFun h ⟨k.val, hk⟩
    simpa [histPrefix] using this
  · intro h
    funext k
    exact h _ k.isLt

lemma state_eq_cell {t n : ℕ} (r : ℝ) (hn : n ≤ t) (j : Fin n) (x : Word t) :
    realState r x (t-j.val) = realState r (wordAt (targetInputIndex hn j)
      (histPrefix (targetInputIndex hn j) x) (x (targetInputIndex hn j))) (t-j.val) := by
  unfold realState
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val < t-j.val
  · simp only [hk, ite_true]
    congr 2
    by_cases hki : k.val < (targetInputIndex hn j).val
    · simp [wordAt, histPrefix, hki]
    · have hki' : k = targetInputIndex hn j := by
        apply Fin.ext
        dsimp [targetInputIndex] at *
        have := j.isLt
        omega
      subst k
      simp [wordAt_bit]
  · simp [hk]

lemma state_diff {t n : ℕ} (r : ℝ) (hn : n ≤ t) (j : Fin n)
    (h : Fin (targetInputIndex hn j).val → Bool) :
    realState r (wordAt (targetInputIndex hn j) h true) (t-j.val) -
      realState r (wordAt (targetInputIndex hn j) h false) (t-j.val) = 1-r := by
  let i := targetInputIndex hn j
  have hi : i.val < t-j.val := by dsimp [i, targetInputIndex]; have := j.isLt; omega
  have hexp : t-j.val-1-i.val = 0 := by dsimp [i, targetInputIndex]; have := j.isLt; omega
  unfold realState
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp [hi, hexp, i, wordAt_bit]
  · intro k _ hki
    by_cases hk : k.val < t-j.val
    · have hlt : k.val < i.val := by
        have := j.isLt
        dsimp [i, targetInputIndex] at *
        have hkne : k.val ≠ t-1-j.val := by
          intro heq
          apply hki
          apply Fin.ext
          simpa [i, targetInputIndex] using heq
        omega
      simp [hk, wordAt, i, hlt]
    · simp [hk]
  · simp


noncomputable def sampleCell {t : ℕ} {R M : Type*} (i : Fin t)
    (encode : Word t → R → M) (a : Word t × R) : M × (Fin i.val → Bool) × Bool :=
  (encode a.1 a.2, histPrefix i a.1, a.1 i)

lemma sum_grouped {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (v : A → ℝ) (g : B → ℝ) :
    (∑ a, v a * g (f a)) = ∑ b : B, (∑ a : A, if f a = b then v a else 0) * g b := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

lemma cell_eq_group {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M] [DecidableEq M]
    (e : RealExperiment t n R M) (i : Fin t) (m : M)
    (h : Fin i.val → Bool) (b : Bool) :
    cellMass e i m (wordAt i h false) b =
      (∑ a : Word t × R, if sampleCell i e.encode a = (m,h,b) then e.seedWeight a.2 else 0) /
        (2^t : ℝ) := by
  classical
  unfold cellMass
  simp only [Fintype.sum_prod_type]
  apply congrArg (fun a : ℝ => a / (2^t : ℝ))
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro seed _
  have hprefix : (∀ k : Fin t, k.val < i.val → x k = wordAt i h false k) ↔
      histPrefix i x = h := by
    rw [← prefix_eq_iff, prefix_wordAt]
  simp only [hprefix, sampleCell, Prod.mk.injEq]
  simp only [and_comm, and_left_comm, and_assoc]

lemma error_eq_prefix {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) (m : M) (x : Word t) :
    conditionalError e i m x = conditionalError e i m (wordAt i (histPrefix i x) false) := by
  have hmass (b : Bool) : cellMass e i m x b =
      cellMass e i m (wordAt i (histPrefix i x) false) b := by
    classical
    unfold cellMass
    apply congrArg (fun a : ℝ => a / (2^t : ℝ))
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro seed _
    have hp : (∀ k : Fin t, k.val < i.val → y k = x k) ↔
        (∀ k : Fin t, k.val < i.val → y k = wordAt i (histPrefix i x) false k) := by
      rw [← prefix_eq_iff, ← prefix_eq_iff, prefix_wordAt]
    simp only [hp]
  simp only [conditionalError, hmass]

lemma weighted_partition {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (i : Fin t)
    (g : M × (Fin i.val → Bool) × Bool → ℝ) :
    (∑ x : Word t, ∑ seed : R, e.seedWeight seed * g (sampleCell i e.encode (x, seed))) /
      (2^t : ℝ) =
    ∑ m : M, ∑ h : (Fin i.val → Bool), ∑ b : Bool,
      cellMass e i m (wordAt i h false) b * g (m,h,b) := by
  classical
  have h := sum_grouped (sampleCell i e.encode) (fun a : Word t × R => e.seedWeight a.2) g
  simp only [Fintype.sum_prod_type] at h
  rw [h]
  simp only [cell_eq_group, Fintype.sum_prod_type, Finset.sum_div]
  congr 1
  funext m
  congr 1
  funext hist
  congr 1
  funext b
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring

/-- Fixed-age risk dominates the conditional bit error. -/
theorem age_risk_ge_error {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (hn : n ≤ t) (j : Fin n) (r : ℝ) :
    (1-r)^2 * ((∑ x : Word t, ∑ seed : R,
      e.seedWeight seed * conditionalError e (targetInputIndex hn j) (e.encode x seed) x) /
      (2^t : ℝ)) / 2 ≤
    (∑ x : Word t, ∑ seed : R,
      e.seedWeight seed * (realState r x (t-j.val) - e.read (e.encode x seed) j)^2) /
      (2^t : ℝ) := by
  classical
  let i := targetInputIndex hn j
  let er : M × (Fin i.val → Bool) × Bool → ℝ := fun c =>
    conditionalError e i c.1 (wordAt i c.2.1 false)
  let loss : M × (Fin i.val → Bool) × Bool → ℝ := fun c =>
    (realState r (wordAt i c.2.1 c.2.2) (t-j.val) - e.read c.1 j)^2
  have he := weighted_partition e i er
  have hr := weighted_partition e i loss
  have he' : (∑ x : Word t, ∑ seed : R,
      e.seedWeight seed * conditionalError e i (e.encode x seed) x) / (2^t : ℝ) =
      ∑ m : M, ∑ h : (Fin i.val → Bool), ∑ b : Bool,
        cellMass e i m (wordAt i h false) b * er (m,h,b) := by
    convert he using 1
    simp only [er, sampleCell]
    apply congrArg (fun a : ℝ => a / (2^t : ℝ))
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro seed _
    rw [error_eq_prefix]
  have hr' : (∑ x : Word t, ∑ seed : R,
      e.seedWeight seed * (realState r x (t-j.val) - e.read (e.encode x seed) j)^2) /
      (2^t : ℝ) =
      ∑ m : M, ∑ h : (Fin i.val → Bool), ∑ b : Bool,
        cellMass e i m (wordAt i h false) b * loss (m,h,b) := by
    convert hr using 1
    simp only [loss, sampleCell]
    apply congrArg (fun a : ℝ => a / (2^t : ℝ))
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro seed _
    rw [state_eq_cell r hn j x]
  change (1-r)^2 * ((∑ x : Word t, ∑ seed : R,
      e.seedWeight seed * conditionalError e i (e.encode x seed) x) / (2^t : ℝ)) / 2 ≤ _
  rw [he', hr']
  simp only [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_le_sum
  intro m _
  apply Finset.sum_le_sum
  intro h _
  have hc := ConditionalEntropy.cell_mse_ge_conditionalError e i m (wordAt i h false)
    (realState r (wordAt i h false) (t-j.val))
    (realState r (wordAt i h true) (t-j.val)) (e.read m j)
  have hd := state_diff r hn j h
  change realState r (wordAt i h true) (t-j.val) -
    realState r (wordAt i h false) (t-j.val) = 1-r at hd
  rw [hd] at hc
  simp only [Fintype.sum_bool, er, loss] at *
  nlinarith

/-- The actual independent-uniform age risk bounds the corresponding mean
conditional error. This holds for every real decay parameter. -/
theorem realMeanRisk_ge_meanConditionalError {t n : ℕ} {R M : Type*}
    [Fintype R] [Fintype M] (e : RealExperiment t n R M) (hn : n ≤ t) (r : ℝ) :
    (1-r)^2 * meanConditionalError e hn / 2 ≤ realMeanRisk r e := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => age_risk_ge_error e hn j r)
  have hs' := div_le_div_of_nonneg_right hs (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
  have heq : (∑ j : Fin n, (1-r)^2 *
      ((∑ x : Word t, ∑ seed : R, e.seedWeight seed *
        conditionalError e (targetInputIndex hn j) (e.encode x seed) x) / (2^t : ℝ)) / 2) /
      (n : ℝ) = (1-r)^2 * meanConditionalError e hn / 2 := by
    simp only [meanConditionalError, Finset.sum_div, Finset.mul_sum]
    congr 1
    funext j
    congr 1
    funext x
    congr 1
    funext seed
    ring
  have hr : (∑ j : Fin n, (∑ x : Word t, ∑ seed : R, e.seedWeight seed *
      (realState r x (t-j.val) - e.read (e.encode x seed) j)^2) / (2^t : ℝ)) /
      (n : ℝ) = realMeanRisk r e := by
    simp only [realMeanRisk, Finset.sum_div]
  rw [heq, hr] at hs'
  exact hs'

/-- The remaining entropy-chain proposition implies the manuscript converse. -/
theorem converse_of_conditionalEntropy (h : ConditionalEntropyObligation) :
    ConverseObligation := by
  intro t n S R M _ _ e r p hn0 hn hcard hr0 hr1 hp0 hp1 hent
  have hp := h t n S R M e hn p hn0 hcard hp0 hp1 hent
  have hm := realMeanRisk_ge_meanConditionalError e hn r
  have hc : (1-r)^2 * p / 2 ≤ (1-r)^2 * meanConditionalError e hn / 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg (1-r))) (by norm_num)
  exact hc.trans hm

#print axioms realMeanRisk_ge_meanConditionalError
#print axioms converse_of_conditionalEntropy

#print axioms age_risk_ge_error

#print axioms weighted_partition

#print axioms state_eq_cell
#print axioms state_diff
end TaskMemManuscript.StochasticConverseRisk
