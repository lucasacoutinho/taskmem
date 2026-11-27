import CausalMemory.Capacity

/-! Exact public-clock capacity for coarse retrospective queries at horizon `m*L`. -/
namespace CausalMemory.Binary

/-- The newest sample has age `t % L`; the remaining samples are spaced `L` apart. -/
private def strideSamples (L s : ℕ) (h : List Bool) : Bits s := fun i =>
  h[h.length % L + L*i.val]?.getD false

private def stridePush (L : ℕ) {s : ℕ} (t : ℕ) (b : Bool) (state : Bits s) : Bits s :=
  if t % L + 1 = L then shift b state else state

private theorem stride_run (L s : ℕ) (hL : 0 < L) (h : List Bool) :
    timedRun (strideSamples L s []) (stridePush L) h = strideSamples L s h := by
  induction h with
  | nil => rfl
  | cons b h ih =>
    rw [timedRun, ih]
    have phase := Nat.mod_lt h.length hL
    have next : (h.length + 1) % L = (h.length % L + 1) % L := (Nat.mod_add_mod ..).symm
    by_cases takeSample : h.length % L + 1 = L
    · simp only [stridePush, ite_eq_left takeSample]
      rw [takeSample, Nat.mod_self] at next
      funext ⟨i, hi⟩
      cases i with
      | zero => simp [shift, strideSamples, next]
      | succ i =>
        have offset : L*(i+1) = (h.length % L + L*i) + 1 := by rw [Nat.mul_succ]; omega
        simp [shift, strideSamples, next, offset]
    · have before := Nat.mod_eq_of_lt (show h.length % L + 1 < L by omega)
      rw [before] at next
      funext i
      simp [stridePush, takeSample, strideSamples, next, Nat.add_right_comm]

/-- First register position whose sample is at least `j` events old. -/
private def sampleIndex (L phase j : ℕ) : ℕ := (j + (L-1-phase)) / L

private noncomputable def strideRead (r : ℝ) (L : ℕ) {s : ℕ} (state : Bits s) (t j : ℕ) : ℝ :=
  let i := sampleIndex L (t % L) j
  let b := if h : i < s then state ⟨i,h⟩ else false
  let w := (1-r)*r^(L-1)
  if b then (1+w)/2 else (1-w)/2

/-- The clock drives a shift every `L` events. Every admissible target has a retained
sample at lag at most `L-1`, including zero padding before the first sample. -/
theorem stride_fits_with_clock {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (L m s : ℕ)
    (hL : 0 < L) (budget : m+1 ≤ s) (tolerance : 1-(1-r)*r^(L-1) ≤ 2*ε) :
    FitsWithClock r ε (m*L) s := by
  refine ⟨strideSamples L s [], stridePush L, strideRead r L, ?_⟩
  intro h j hj _
  rw [stride_run L s hL]
  let p := h.length % L
  have phase : p < L := Nat.mod_lt _ hL
  let i := sampleIndex L p j
  have within : i < s := by
    apply lt_of_lt_of_le _ budget
    apply (Nat.div_lt_iff_lt_mul hL).2
    rw [Nat.succ_mul]
    omega
  have offset : j ≤ p + L*i ∧ p + L*i < j+L := by
    have remainder := Nat.mod_lt (j + (L-1-p)) hL
    have division := Nat.mod_add_div (j + (L-1-p)) L
    change (j + (L-1-p)) % L + L*i = _ at division
    omega
  let lag := p + L*i - j
  have hlag : lag ≤ L-1 := by dsimp [lag]; omega
  have location : j + lag = p + L*i := by dsimp [lag]; omega
  have sample := one_sample_error hr hr1 (h.drop j) lag (L-1) hlag
  simp only [List.getElem?_drop, location] at sample
  change |(if (if hi : i < s then strideSamples L s h ⟨i,hi⟩ else false) then _ else _)
      - value r (h.drop j)| ≤ ε
  rw [dite_eq_left within]
  exact sample.trans (by linarith)

/-- Every positive stride has a nonempty error band for decay strictly between zero and one half. -/
theorem stride_threshold_lt {r : ℝ} (hr : 0 < r) (hrhalf : r < 1/2) {L : ℕ} (hL : 0 < L) :
    1-(1-r)*r^(L-1) < 1-r^L := by
  cases L with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ']
    exact sub_lt_sub_left (mul_lt_mul_of_pos_right (by linarith : r < 1-r) (pow_pos hr k)) _

/-- Exact fixed bit width throughout the coarse error band. Equality is admitted
at the sampling threshold; packing requires strict separation at the other end. -/
theorem stride_capacity_with_clock {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (L m s : ℕ)
    (hL : 0 < L) (tolerance : 1-(1-r)*r^(L-1) ≤ 2*ε) (gap : 2*ε < 1-r^L) :
    FitsWithClock r ε (m*L) s ↔ m+1 ≤ s := by
  constructor
  · rintro ⟨initial, push, read, good⟩
    have lower := stride_cardinal_lower_bound_with_clock L m gap (timedRun initial push) read good
    have bits : (2 : ℕ)^(m+1) ≤ 2^s := by simpa [Bits] using lower
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bits
  · intro budget
    exact stride_fits_with_clock hr hr1 L m s hL budget tolerance

/-- In particular, horizon eight costs five bits with public elapsed time. -/
theorem quarter_stride_two_with_clock (m s : ℕ) :
    FitsWithClock (1/4) (13/32) (m*2) s ↔ m+1 ≤ s := by
  apply stride_capacity_with_clock <;> norm_num

end CausalMemory.Binary
