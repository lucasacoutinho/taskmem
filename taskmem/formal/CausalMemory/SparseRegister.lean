import CausalMemory.Register

/-! A coarser tolerance makes subsampling possible. The phase of the sampler is
one of the retained bits. All histories are newest first. -/
namespace CausalMemory.Binary

private def evenTime (h : List Bool) : Bool := decide (h.length % 2 = 0)

private def sampled {m : ℕ} (h : List Bool) : Bits (m+1) := fun i =>
  h[(if evenTime h then 0 else 1) + 2*i.val]?.getD false

/-- Coordinate zero tracks the clock modulo two. The other coordinates hold
every second event, in order from the most recent sample. -/
private def packed (m : ℕ) (h : List Bool) : Bits (m+2) :=
  Fin.cases (evenTime h) (sampled h)

private def pushSample {m : ℕ} (b : Bool) (s : Bits (m+2)) : Bits (m+2) :=
  Fin.cases (!s 0) (if s 0 then (fun i => s i.succ) else shift b (fun i => s i.succ))

private theorem phase_cons (b : Bool) (h : List Bool) : evenTime (b::h) = !evenTime h := by
  unfold evenTime
  simp only [List.length_cons]
  by_cases hp : h.length % 2 = 0
  · simp [hp, show (h.length+1)%2 ≠ 0 by omega]
  · simp [hp, show (h.length+1)%2 = 0 by omega]

private theorem packed_cons (m : ℕ) (b : Bool) (h : List Bool) :
    packed m (b::h) = pushSample b (packed m h) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [packed, pushSample] using phase_cons b h
  · cases p : evenTime h with
    | true =>
      simp [packed, pushSample, sampled, phase_cons, p, Nat.add_comm 1]
    | false =>
      simp only [packed, pushSample, Fin.cases_zero, Fin.cases_succ, p,
        Bool.false_eq_true, ↓reduceIte]
      obtain ⟨j, hj⟩ := j
      cases j with
      | zero => simp [sampled, shift, phase_cons, p]
      | succ j =>
        simp [sampled, shift, phase_cons, p, Nat.mul_succ,
          Nat.add_comm 1]

private theorem packed_run (m : ℕ) (h : List Bool) :
    h.foldr pushSample (packed m []) = packed m h := by
  induction h with
  | nil => rfl
  | cons b h ih => simpa only [List.foldr_cons, ih] using (packed_cons m b h).symm

private theorem pinned_bit_bounds {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : List Bool) (i : ℕ) :
    (h[i]?.getD false = true → (1-r)*r^i ≤ value r h) ∧
    (h[i]?.getD false = false → value r h ≤ 1-(1-r)*r^i) := by
  induction i generalizing h with
  | zero =>
    cases h with
    | nil => simp [value, hr]
    | cons b t =>
      have lo := mul_nonneg hr (value_nonneg hr hr1 t)
      have hi := mul_le_mul_of_nonneg_left (value_le_one hr hr1 t) hr
      cases b <;> simp [value] <;> linarith
  | succ i ih =>
    have bit : h[i+1]? = h.tail[i]? := by cases h <;> simp
    have step : r * value r h.tail ≤ value r h ∧ value r h ≤ r * value r h.tail + (1-r) := by
      cases h with
      | nil => simp [value, hr1]
      | cons b t => cases b <;> simp [value, hr1]
    rw [bit, pow_succ]
    constructor
    · intro hb
      linarith only [step.1, mul_le_mul_of_nonneg_left ((ih h.tail).1 hb) hr]
    · intro hb
      linarith only [step.2, mul_le_mul_of_nonneg_left ((ih h.tail).2 hb) hr]

/-- A sampled bit at lag at most `k` fixes a contribution of at least
`(1-r)*r^k`. Missing inputs before time zero are interpreted as zero. -/
theorem one_sample_error {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (h : List Bool)
    (i k : ℕ) (hi : i ≤ k) :
    let w := (1-r)*r^k
    let center := if h[i]?.getD false then (1+w)/2 else (1-w)/2
    |center - value r h| ≤ (1-w)/2 := by
  dsimp only
  have weight := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr1 hi) (sub_nonneg.mpr hr1)
  have bounds := pinned_bit_bounds hr hr1 h i
  cases hb : h[i]?.getD false
  · simp only [Bool.false_eq_true, ↓reduceIte, abs_le]
    constructor <;> linarith [bounds.2 hb, value_nonneg hr hr1 h]
  · simp only [↓reduceIte, abs_le]
    constructor <;> linarith [bounds.1 hb, value_le_one hr hr1 h]

private noncomputable def readSample {m : ℕ} (r : ℝ) (s : Bits (m+2)) (j : ℕ) : ℝ :=
  let i := (j + (if s 0 then 1 else 0))/2
  let b := if hi : i < m+1 then s (Fin.succ ⟨i,hi⟩) else false
  if b then (1+r*(1-r))/2 else (1-r*(1-r))/2

/-- One phase bit and `m+1` sampled inputs suffice for horizon `2*m` once
the allowable error reaches half the widest single-sample interval. -/
theorem alternate_sample_fits {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (m : ℕ)
    (tolerance : 1-r*(1-r) ≤ 2*ε) : Fits r ε (2*m) (m+2) := by
  refine ⟨packed m [], pushSample, readSample r, ?_⟩
  intro h j hj _
  rw [packed_run]
  let p := if evenTime h then 0 else 1
  let i := (j + (if evenTime h then 1 else 0))/2
  have within : i < m+1 := by dsimp [i]; split <;> omega
  have offset : j ≤ p+2*i ∧ p+2*i ≤ j+1 := by
    dsimp [p, i]; split <;> omega
  let lag := p+2*i-j
  have hlag : lag ≤ 1 := by dsimp [lag]; omega
  have bits : (h.drop j)[lag]?.getD false = h[p+2*i]?.getD false := by
    simp only [List.getElem?_drop, show j+lag = p+2*i by dsimp [lag]; omega]
  have bound := one_sample_error hr hr1 (h.drop j) lag 1 hlag
  simp only [pow_one, mul_comm (1-r) r] at bound
  change |(if (h.drop j)[lag]?.getD false then _ else _) - _| ≤ _ at bound
  rw [bits] at bound
  have read_eq : readSample r (packed m h) j =
      (if h[p+2*i]?.getD false then (1+r*(1-r))/2 else (1-r*(1-r))/2) := by
    simp only [readSample, packed, Fin.cases_zero]
    change (if (if hidx : i < m+1 then _ else false) then _ else _) = _
    rw [dite_eq_left within]
    rfl
  rw [read_eq]
  exact bound.trans (by linarith)

end CausalMemory.Binary
