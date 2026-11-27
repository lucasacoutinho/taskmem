import TaskMemManuscript.StochasticRecall

/-! Uniform finite fair-bit projection for the stochastic recall model. -/
namespace TaskMemManuscript.SamplerConditionalVariance

open scoped BigOperators
open StochasticRecall

noncomputable section

variable {t : ℕ}

/-- Flip exactly one coordinate of a finite source word. -/
def flip (i : Fin t) (x : Word t) : Word t := Function.update x i (!x i)

@[simp] theorem flip_self (i : Fin t) (x : Word t) : flip i x i = !x i := by
  simp [flip]

@[simp] theorem flip_other (i j : Fin t) (x : Word t) (h : j ≠ i) :
    flip i x j = x j := by simp [flip, h]

@[simp] theorem flip_flip (i : Fin t) (x : Word t) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst j; simp
  · simp [flip_other, h]

def flipEquiv (i : Fin t) : Word t ≃ Word t where
  toFun := flip i
  invFun := flip i
  left_inv := flip_flip i
  right_inv := flip_flip i

/-- Centered Bernoulli coordinate, with values ±1/2. -/
def centered (x : Word t) (i : Fin t) : ℝ := (if x i then 1 else 0) - 1/2

@[simp] theorem centered_flip_self (i : Fin t) (x : Word t) :
    centered (flip i x) i = -centered x i := by
  cases h : x i <;> simp [centered, h] <;> norm_num

@[simp] theorem centered_flip_other (i j : Fin t) (x : Word t) (h : j ≠ i) :
    centered (flip i x) j = centered x j := by simp [centered, flip_other, h]

@[simp] theorem centered_sq (x : Word t) (i : Fin t) : centered x i ^ 2 = 1/4 := by
  cases h : x i <;> simp [centered, h] <;> norm_num

/-- A function antisymmetric under a bit flip has zero uniform sum. -/
theorem sum_eq_zero_of_flip (i : Fin t) (f : Word t → ℝ)
    (h : ∀ x, f (flip i x) = -f x) : ∑ x, f x = 0 := by
  have he := (flipEquiv i).sum_comp f
  have hn : (∑ x, f (flip i x)) = -(∑ x, f x) := by simp [h]
  change (∑ x, f (flip i x)) = ∑ x, f x at he
  rw [hn] at he
  linarith

/-- An omitted coordinate is orthogonal to every function unchanged by flipping it. -/
theorem centered_orthogonal (i : Fin t) (f : Word t → ℝ)
    (h : ∀ x, f (flip i x) = f x) : ∑ x, centered x i * f x = 0 := by
  apply sum_eq_zero_of_flip i
  intro x
  simp [h]

/-- Distinct fair coordinates are orthogonal. -/
theorem centered_cross (i j : Fin t) (h : i ≠ j) :
    ∑ x : Word t, centered x i * centered x j = 0 := by
  apply centered_orthogonal i
  intro x
  exact centered_flip_other i j x (Ne.symm h)

/-- The unnormalized second moment of one centered coordinate. -/
theorem centered_second (i : Fin t) :
    ∑ x : Word t, centered x i * centered x i = (2^t : ℝ)/4 := by
  simp only [← sq, centered_sq, Finset.sum_const, Finset.card_univ]
  simp [Word, div_eq_mul_inv]

/-- A retained-bit decoder is unchanged by flips outside its information set. -/
def Retained (s : Finset (Fin t)) (f : Word t → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

theorem retained_flip (s : Finset (Fin t)) (f : Word t → ℝ)
    (hf : Retained s f) (i : Fin t) (hi : i ∉ s) (x : Word t) :
    f (flip i x) = f x := by
  apply hf
  intro j hj
  exact flip_other i j x (by intro h; subst j; contradiction)

/-- The unnormalized covariance of two coordinates. -/
theorem weighted_cross (a : Fin t → ℝ) (i j : Fin t) :
    (∑ x : Word t, (a i * centered x i) * (a j * centered x j)) =
      if i = j then a i ^ 2 * ((2^t : ℝ)/4) else 0 := by
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte]
    calc
      (∑ x : Word t, (a i * centered x i) * (a i * centered x i)) =
          a i ^ 2 * ∑ x : Word t, (centered x i * centered x i) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ = _ := by rw [centered_second]
  · simp only [h]
    calc
      (∑ x : Word t, (a i * centered x i) * (a j * centered x j)) =
          (a i * a j) * ∑ x : Word t, (centered x i * centered x j) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
      _ = 0 := by rw [centered_cross i j h]; ring

/-- Exact second moment for an arbitrary finite set of fair innovations. -/
theorem residual_second (s : Finset (Fin t)) (a : Fin t → ℝ) :
    (∑ x : Word t, (∑ i ∈ s, a i * centered x i)^2) =
      (∑ i ∈ s, a i^2) * ((2^t : ℝ)/4) := by
  calc
    (∑ x : Word t, (∑ i ∈ s, a i * centered x i)^2) =
      ∑ x : Word t, ∑ i ∈ s, ∑ j ∈ s,
        (a i * centered x i) * (a j * centered x j) := by
          apply Finset.sum_congr rfl; intro x _
          rw [sq, Finset.sum_mul_sum]
    _ = ∑ i ∈ s, ∑ j ∈ s, ∑ x : Word t,
        (a i * centered x i) * (a j * centered x j) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
    _ = (∑ i ∈ s, a i^2) * ((2^t : ℝ)/4) := by
          simp only [weighted_cross]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i hi
          simp [hi]

/-- The omitted linear combination is orthogonal to every retained-bit function. -/
theorem residual_orthogonal (s : Finset (Fin t)) (a : Fin t → ℝ)
    (f : Word t → ℝ) (hf : Retained s f) :
    ∑ x : Word t, (∑ i ∈ Finset.univ \ s, a i * centered x i) * f x = 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have hin : i ∉ s := (Finset.mem_sdiff.mp hi).2
  calc
    (∑ x : Word t, a i * centered x i * f x) =
        a i * ∑ x : Word t, centered x i * f x := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
    _ = 0 := by rw [centered_orthogonal i f (retained_flip s f hf i hin)]; ring

/-- Uniform squared error decomposes into omitted innovation variance plus
squared distance from the retained-coordinate projection. The decoder is any
function of the retained coordinates, not necessarily linear. -/
theorem finite_projection (s : Finset (Fin t)) (a : Fin t → ℝ)
    (b : ℝ) (decoder : Word t → ℝ) (hd : Retained s decoder) :
    let projection : Word t → ℝ := fun x => b + ∑ i ∈ s, a i * centered x i
    let residual : Word t → ℝ := fun x => ∑ i ∈ Finset.univ \ s, a i * centered x i
    (∑ x : Word t, (projection x + residual x - decoder x)^2) =
      (∑ i ∈ Finset.univ \ s, a i^2) * ((2^t : ℝ)/4) +
        ∑ x : Word t, (projection x - decoder x)^2 := by
  dsimp only
  let d : Word t → ℝ := fun x => (b + ∑ i ∈ s, a i * centered x i) - decoder x
  have hd' : Retained s d := by
    intro x y hxy
    dsimp [d]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl; intro i hi; simp [centered, hxy i hi]
    · exact hd x y hxy
  have hz := residual_orthogonal s a d hd'
  have hs := residual_second (Finset.univ \ s) a
  calc
    (∑ x : Word t, (b + (∑ i ∈ s, a i * centered x i) +
        (∑ i ∈ Finset.univ \ s, a i * centered x i) - decoder x)^2) =
      (∑ x : Word t, (∑ i ∈ Finset.univ \ s, a i * centered x i)^2) +
      2 * (∑ x : Word t, (∑ i ∈ Finset.univ \ s, a i * centered x i) * d x) +
      ∑ x : Word t, (d x)^2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; dsimp [d]; ring
    _ = _ := by rw [hz, hs]; simp [d]

/-- Coefficient of the zero-initialized state after `u` inputs. Word index
`i` represents the paper's innovation `X_(i+1)`. -/
def stateCoefficient (r : ℝ) (u : ℕ) (i : Fin t) : ℝ :=
  if i.val < u then (1-r) * r^(u-1-i.val) else 0

/-- Retained even-time innovations for the sampler. Negative sample times are
not represented in a zero-initialized finite word. -/
def samplerRetained (S t : ℕ) : Finset (Fin t) := by
  classical
  exact Finset.univ.filter fun i => ∃ k ∈ Finset.range (S-1),
    sampleIndex t k = (i.val + 1 : ℤ)

/-- The retained-coordinate estimator of the finite zero-initialized state. -/
def stateProjection (r : ℝ) (u : ℕ) (s : Finset (Fin t)) (x : Word t) : ℝ :=
  (∑ i : Fin t, stateCoefficient r u i / 2) +
    ∑ i ∈ s, stateCoefficient r u i * centered x i

/-- Rewrite the actual state as retained projection plus omitted innovations. -/
theorem realState_decompose (r : ℝ) (u : ℕ) (s : Finset (Fin t)) (x : Word t) :
    realState r x u = stateProjection r u s x +
      ∑ i ∈ Finset.univ \ s, stateCoefficient r u i * centered x i := by
  have hsplit := Finset.sum_sdiff (Finset.subset_univ s)
      (f := fun i => stateCoefficient r u i * centered x i)
  have hstate : realState r x u = ∑ i : Fin t,
      (stateCoefficient r u i / 2 + stateCoefficient r u i * centered x i) := by
    unfold realState
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < u <;> cases hb : x i <;>
      simp [stateCoefficient, centered, hi, hb] <;> ring
  rw [hstate, Finset.sum_add_distrib]
  unfold stateProjection
  rw [← hsplit]
  ring

/-- Exact finite zero-initialized state error for every retained-bit decoder.
The final term is nonnegative, so the projection is an MMSE estimator. -/
theorem realState_projection (r : ℝ) (u : ℕ) (s : Finset (Fin t))
    (decoder : Word t → ℝ) (hd : Retained s decoder) :
    (∑ x : Word t, (realState r x u - decoder x)^2) =
      (∑ i ∈ Finset.univ \ s, (stateCoefficient r u i)^2) * ((2^t : ℝ)/4) +
        ∑ x : Word t, (stateProjection r u s x - decoder x)^2 := by
  have h := finite_projection s (stateCoefficient r u)
    (∑ i : Fin t, stateCoefficient r u i / 2) decoder hd
  dsimp only at h
  simp_rw [realState_decompose r u s]
  simpa only [stateProjection] using h

/-- The sampler's retained samples reveal exactly the corresponding word
coordinates. This finite theorem covers startup and filled finite histories;
it does not assert a two-sided stationary limit. -/
theorem sampler_projection (r : ℝ) (S t u : ℕ)
    (decoder : Word t → ℝ) (hd : Retained (samplerRetained S t) decoder) :
    (∑ x : Word t, (realState r x u - decoder x)^2) =
      (∑ i ∈ Finset.univ \ samplerRetained S t, (stateCoefficient r u i)^2) *
          ((2^t : ℝ)/4) +
        ∑ x : Word t, (stateProjection r u (samplerRetained S t) x - decoder x)^2 :=
  realState_projection r u (samplerRetained S t) decoder hd

/-- The explicit projection uses only retained bits. -/
theorem stateProjection_retained (r : ℝ) (u : ℕ) (s : Finset (Fin t)) :
    Retained s (stateProjection r u s) := by
  intro x y hxy
  unfold stateProjection
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [centered, hxy i hi]

/-- No retained-bit decoder has lower uniform MSE than the projection. -/
theorem stateProjection_optimal (r : ℝ) (u : ℕ) (s : Finset (Fin t))
    (decoder : Word t → ℝ) (hd : Retained s decoder) :
    (∑ x : Word t, (realState r x u - stateProjection r u s x)^2) ≤
      ∑ x : Word t, (realState r x u - decoder x)^2 := by
  rw [realState_projection r u s decoder hd,
    realState_projection r u s (stateProjection r u s) (stateProjection_retained r u s)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
  apply le_add_of_nonneg_right
  exact Finset.sum_nonneg fun x _ => sq_nonneg (stateProjection r u s x - decoder x)

/-- Under the uniform fair-bit law, the projection's MSE is exactly one
quarter of the omitted squared coefficients. -/
theorem stateProjection_mse (r : ℝ) (u : ℕ) (s : Finset (Fin t)) :
    (∑ x : Word t, (realState r x u - stateProjection r u s x)^2) / (2^t : ℝ) =
      (∑ i ∈ Finset.univ \ s, (stateCoefficient r u i)^2) / 4 := by
  rw [realState_projection r u s (stateProjection r u s) (stateProjection_retained r u s)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
  have hp : (2^t : ℝ) ≠ 0 := by positivity
  field_simp

/-- Weighted second moment. The weight may select a retained-information
cell; omitted fair bits remain orthogonal within that cell. -/
theorem residual_second_weighted (s : Finset (Fin t)) (a : Fin t → ℝ)
    (w : Word t → ℝ) (hw : Retained s w) :
    (∑ x : Word t, w x * (∑ i ∈ Finset.univ \ s, a i * centered x i)^2) =
      (∑ i ∈ Finset.univ \ s, a i^2 / 4) * (∑ x : Word t, w x) := by
  let omitted := Finset.univ \ s
  have cross : ∀ i ∈ omitted, ∀ j ∈ omitted,
      (∑ x : Word t, w x * ((a i * centered x i) * (a j * centered x j))) =
        if i = j then (a i^2 / 4) * (∑ x : Word t, w x) else 0 := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = (a i ^ 2 * w x) * (centered x i)^2 := by ring
        _ = _ := by rw [centered_sq]; ring
    · have hin : i ∉ s := (Finset.mem_sdiff.mp hi).2
      have horth := centered_orthogonal i (fun x => centered x j * w x) (by
        intro x
        rw [centered_flip_other i j x (Ne.symm hij), retained_flip s w hw i hin])
      simp only [hij, ↓reduceIte]
      calc
        (∑ x : Word t, w x * ((a i * centered x i) * (a j * centered x j))) =
            (a i * a j) * ∑ x : Word t, centered x i * (centered x j * w x) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
        _ = 0 := by rw [horth]; ring
  change (∑ x : Word t, w x * (∑ i ∈ omitted, a i * centered x i)^2) =
    (∑ i ∈ omitted, a i^2 / 4) * (∑ x : Word t, w x)
  calc
    (∑ x : Word t, w x * (∑ i ∈ omitted, a i * centered x i)^2) =
        ∑ x : Word t, ∑ i ∈ omitted, ∑ j ∈ omitted,
          w x * ((a i * centered x i) * (a j * centered x j)) := by
            apply Finset.sum_congr rfl; intro x _
            rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    _ = ∑ i ∈ omitted, ∑ j ∈ omitted, ∑ x : Word t,
          w x * ((a i * centered x i) * (a j * centered x j)) := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
            rw [Finset.sum_comm]
    _ = (∑ i ∈ omitted, a i^2 / 4) * (∑ x : Word t, w x) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i hi
          calc
            _ = ∑ j ∈ omitted, if i = j then (a i^2 / 4) * (∑ x : Word t, w x) else 0 := by
              apply Finset.sum_congr rfl; intro j hj; exact cross i hi j hj
            _ = _ := by simp [hi]

/-- Conditional-cell form of the exact Pythagorean squared-error identity.
Any retained-bit weight can select a cell, without an MMSE assumption. -/
theorem realState_weighted_projection (r : ℝ) (u : ℕ) (s : Finset (Fin t))
    (decoder w : Word t → ℝ) (hd : Retained s decoder) (hw : Retained s w) :
    (∑ x : Word t, w x * (realState r x u - decoder x)^2) =
      (∑ i ∈ Finset.univ \ s, (stateCoefficient r u i)^2 / 4) * (∑ x : Word t, w x) +
        ∑ x : Word t, w x * (stateProjection r u s x - decoder x)^2 := by
  let d : Word t → ℝ := fun x => w x * (stateProjection r u s x - decoder x)
  have hd' : Retained s d := by
    intro x y hxy
    dsimp [d]
    rw [hw x y hxy, stateProjection_retained r u s x y hxy, hd x y hxy]
  have hz := residual_orthogonal s (stateCoefficient r u) d hd'
  have hs := residual_second_weighted s (stateCoefficient r u) w hw
  calc
    (∑ x : Word t, w x * (realState r x u - decoder x)^2) =
      (∑ x : Word t, w x * (∑ i ∈ Finset.univ \ s, stateCoefficient r u i * centered x i)^2) +
        2 * (∑ x : Word t, (∑ i ∈ Finset.univ \ s, stateCoefficient r u i * centered x i) * d x) +
        ∑ x : Word t, w x * (stateProjection r u s x - decoder x)^2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro x _
          rw [realState_decompose r u s x]
          dsimp [d]; ring
    _ = _ := by rw [hz, hs]; ring

/-- Indicator of the retained-bit cell containing the given source word. -/
def cellWeight (s : Finset (Fin t)) (reference x : Word t) : ℝ := by
  classical
  exact if ∀ i ∈ s, x i = reference i then 1 else 0

theorem cellWeight_retained (s : Finset (Fin t)) (reference : Word t) :
    Retained s (cellWeight s reference) := by
  intro x y hxy
  have hiff : (∀ i ∈ s, x i = reference i) ↔ (∀ i ∈ s, y i = reference i) := by
    constructor <;> intro h i hi
    · rw [← hxy i hi]; exact h i hi
    · rw [hxy i hi]; exact h i hi
  simp only [cellWeight, hiff]

theorem cellWeight_nonneg (s : Finset (Fin t)) (reference x : Word t) :
    0 ≤ cellWeight s reference x := by
  unfold cellWeight
  split <;> norm_num

theorem cellWeight_sum_pos (s : Finset (Fin t)) (reference : Word t) :
    0 < ∑ x : Word t, cellWeight s reference x := by
  have hone : cellWeight s reference reference = 1 := by simp [cellWeight]
  have hle : cellWeight s reference reference ≤ ∑ x : Word t, cellWeight s reference x :=
    Finset.single_le_sum (fun x _ => cellWeight_nonneg s reference x) (Finset.mem_univ reference)
  linarith

/-- Exact MSE conditioned on any retained-bit cell for an arbitrary decoder. -/
theorem cell_conditional_mse (r : ℝ) (u : ℕ) (s : Finset (Fin t))
    (reference : Word t) (decoder : Word t → ℝ) (hd : Retained s decoder) :
    (∑ x : Word t, cellWeight s reference x * (realState r x u - decoder x)^2) /
        (∑ x : Word t, cellWeight s reference x) =
      (∑ i ∈ Finset.univ \ s, (stateCoefficient r u i)^2 / 4) +
      (∑ x : Word t, cellWeight s reference x * (stateProjection r u s x - decoder x)^2) /
        (∑ x : Word t, cellWeight s reference x) := by
  rw [realState_weighted_projection r u s decoder (cellWeight s reference) hd
    (cellWeight_retained s reference)]
  have hp := (cellWeight_sum_pos s reference).ne'
  field_simp

/-- In every retained-bit cell, the explicit projection has exactly the
omitted innovation variance. -/
theorem cell_projection_mse (r : ℝ) (u : ℕ) (s : Finset (Fin t))
    (reference : Word t) :
    (∑ x : Word t, cellWeight s reference x *
      (realState r x u - stateProjection r u s x)^2) /
        (∑ x : Word t, cellWeight s reference x) =
      ∑ i ∈ Finset.univ \ s, (stateCoefficient r u i)^2 / 4 := by
  rw [cell_conditional_mse r u s reference (stateProjection r u s)
    (stateProjection_retained r u s)]
  simp

/-- No retained-bit decoder improves the projection in any cell. -/
theorem cell_projection_optimal (r : ℝ) (u : ℕ) (s : Finset (Fin t))
    (reference : Word t) (decoder : Word t → ℝ) (hd : Retained s decoder) :
    (∑ x : Word t, cellWeight s reference x *
      (realState r x u - stateProjection r u s x)^2) /
        (∑ x : Word t, cellWeight s reference x) ≤
    (∑ x : Word t, cellWeight s reference x * (realState r x u - decoder x)^2) /
        (∑ x : Word t, cellWeight s reference x) := by
  rw [cell_projection_mse, cell_conditional_mse r u s reference decoder hd]
  apply le_add_of_nonneg_right
  apply div_nonneg
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (cellWeight_nonneg s reference x) (sq_nonneg _)
  · exact le_of_lt (cellWeight_sum_pos s reference)

/-- The sampler retains precisely the positive word coordinates among its
`S-1` even sample indices; word coordinate `i` is innovation `X_(i+1)`. -/
theorem samplerRetained_iff (S t : ℕ) (i : Fin t) :
    i ∈ samplerRetained S t ↔ ∃ k ∈ Finset.range (S-1),
      sampleIndex t k = (i.val + 1 : ℤ) := by
  simp [samplerRetained]

/-- A decoder applied to the masked word has only retained information. -/
def visibleWord (s : Finset (Fin t)) (x : Word t) : Fin t → Option Bool :=
  fun i => if i ∈ s then some (x i) else none

theorem visible_decoder_retained (s : Finset (Fin t))
    (decoder : (Fin t → Option Bool) → ℝ) :
    Retained s (fun x => decoder (visibleWord s x)) := by
  intro x y hxy
  apply congrArg decoder
  funext i
  by_cases hi : i ∈ s
  · simp [visibleWord, hi, hxy i hi]
  · simp [visibleWord, hi]

/-- Conditional MSE and optimality for the finite sampler with fixed time
(and hence fixed phase). No initial negative-index samples are assumed. -/
theorem sampler_cell_mmse (r : ℝ) (S t u : ℕ) (reference : Word t)
    (decoder : (Fin t → Option Bool) → ℝ) :
    let s := samplerRetained S t
    let estimate := stateProjection r u s
    let read := fun x => decoder (visibleWord s x)
    ((∑ x : Word t, cellWeight s reference x * (realState r x u - estimate x)^2) /
      (∑ x : Word t, cellWeight s reference x) =
        ∑ i ∈ Finset.univ \ s, (stateCoefficient r u i)^2 / 4) ∧
    ((∑ x : Word t, cellWeight s reference x * (realState r x u - estimate x)^2) /
      (∑ x : Word t, cellWeight s reference x) ≤
      (∑ x : Word t, cellWeight s reference x * (realState r x u - read x)^2) /
      (∑ x : Word t, cellWeight s reference x)) := by
  dsimp only
  exact ⟨cell_projection_mse r u _ reference,
    cell_projection_optimal r u _ reference _ (visible_decoder_retained _ decoder)⟩

#print axioms sampler_cell_mmse

#print axioms cell_conditional_mse
#print axioms cell_projection_mse
#print axioms cell_projection_optimal

#print axioms realState_weighted_projection

#print axioms finite_projection
#print axioms realState_projection
#print axioms sampler_projection
#print axioms stateProjection_optimal
#print axioms stateProjection_mse

end
end TaskMemManuscript.SamplerConditionalVariance
