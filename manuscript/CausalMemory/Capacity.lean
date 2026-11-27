import CausalMemory.Register
import CausalMemory.BinaryPacking
import CausalMemory.SparseRegister
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CausalMemory.Binary

/-- Precision cost in bits, with natural ceiling (hence zero for a coarse tolerance). -/
noncomputable def precisionBits (r ε : ℝ) : ℕ := ⌈Real.log (2*ε) / Real.log r⌉₊

theorem precisionBits_le_iff {r ε : ℝ} (hr : 0 < r) (hr1 : r < 1) (hε : 0 < ε) (n : ℕ) :
    precisionBits r ε ≤ n ↔ r^n ≤ 2*ε := by
  rw [precisionBits, Nat.ceil_le, div_le_iff_of_neg (Real.log_neg hr hr1),
    ← Real.log_pow, Real.log_le_log_iff (pow_pos hr n) (by positivity)]

/-- Update after observing an event. The transition receives the number of
previous events for free, counting from zero. -/
def timedRun {M : Type*} (initial : M) (push : ℕ → Bool → M → M) : List Bool → M
  | [] => initial
  | b :: h => push h.length b (timedRun initial push h)

/-- The decoder and the transition may use the public elapsed time. -/
def FitsWithClock (r ε : ℝ) (D s : ℕ) : Prop :=
  ∃ (initial : Bits s) (push : ℕ → Bool → Bits s → Bits s) (read : Bits s → ℕ → ℕ → ℝ),
    AccurateWithClock r ε D (timedRun initial push) read

theorem Fits.withClock {r ε : ℝ} {D s : ℕ} (h : Fits r ε D s) : FitsWithClock r ε D s := by
  obtain ⟨initial, push, read, acc⟩ := h
  refine ⟨initial, fun _ => push, fun m _ => read m, ?_⟩
  have same (xs : List Bool) : timedRun initial (fun _ => push) xs = xs.foldr push initial := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp only [timedRun, List.foldr_cons, ih]
  intro xs age horizon valid
  simpa only [same] using acc xs age horizon valid

/-- Exact bit capacity with public time. The same-time packing even applies to
arbitrary encoders, whereas this equivalence requires an actual causal realization. -/
theorem fitsWithClock_iff {r ε : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1/2) (hε : 0 < ε)
    (D s : ℕ) (gap : D = 0 ∨ 2*ε < 1-r) :
    FitsWithClock r ε D s ↔ D + precisionBits r ε ≤ s := by
  have hr1 : r < 1 := by linarith
  constructor
  · rintro ⟨initial, push, read, good⟩
    cases depth : precisionBits r ε with
    | zero =>
      have coarse := (precisionBits_le_iff hr hr1 hε 0).1 (by omega)
      simp only [pow_zero] at coarse
      rcases gap with rfl | gap
      · omega
      · linarith
    | succ k =>
      have small : 2*ε < r^k := lt_of_not_ge fun h =>
        (show ¬ precisionBits r ε ≤ k by omega) ((precisionBits_le_iff hr hr1 hε k).2 h)
      have bound := cardinal_strict_lower_bound_with_clock hr hrhalf gap small
        (timedRun initial push) read good
      have strict : (2 : ℕ)^(D+k) < 2^s := by simpa [Bits] using bound
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp strict
      omega
  · intro budget
    exact (register_fits hr.le hr1.le D _ s budget ((precisionBits_le_iff hr hr1 hε _).1 le_rfl)).withClock

/-- Exact retrospective bit capacity with a time-independent update and readout.
At horizon zero the formula holds for every positive tolerance. -/
theorem fits_iff {r ε : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1/2) (hε : 0 < ε)
    (D s : ℕ) (gap : D = 0 ∨ 2*ε < 1-r) :
    Fits r ε D s ↔ D + precisionBits r ε ≤ s :=
  ⟨fun h => (fitsWithClock_iff hr hrhalf hε D s gap).1 h.withClock,
   fun h => register_fits hr.le (by linarith) D _ s h
     ((precisionBits_le_iff hr (by linarith) hε _).1 le_rfl)⟩

/-- At half-unit tolerance the same answer works for every historical state. -/
theorem constant_fits {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (coarse : 1/2 ≤ ε)
    (D : ℕ) : Fits r ε D 0 := by
  refine ⟨Fin.elim0, fun _ s => s, fun _ _ => 1/2, ?_⟩
  intro h j _ _
  have lower := value_nonneg hr hr1 (h.drop j)
  have upper := value_le_one hr hr1 (h.drop j)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Exact real-valued recall has unbounded bit cost, even with a public clock
and even if only the present state is queried. -/
theorem zero_error_impossible {r : ℝ} (hr : 0 < r) (hrhalf : r ≤ 1/2) (D s : ℕ) :
    ¬ FitsWithClock r 0 D s := by
  rintro ⟨initial, push, read, acc⟩
  have bound := cardinal_strict_lower_bound_with_clock (k := s) hr hrhalf
    (Or.inr (by linarith)) (by simpa using pow_pos hr s) (timedRun initial push) read acc
  have strict : (2 : ℕ)^(D+s) < 2^s := by simpa [Bits] using bound
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp strict
  omega

/-- A parameter choice where the two bounds of v0.5 differ: the paper permits
two or three precision bits, and the exact value is three. -/
theorem quarter_at_one_fortieth (D s : ℕ) :
    Fits (1/4) (1/40) D s ↔ D + 3 ≤ s := by
  have prec (n : ℕ) := precisionBits_le_iff (r := (1/4 : ℝ)) (ε := (1/40 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) n
  have upper := (prec 3).2 (by norm_num)
  have lower : ¬ precisionBits (1/4) (1/40) ≤ 2 := fun h => by
    have := (prec 2).1 h
    norm_num at this
  rw [fits_iff (by norm_num) (by norm_num) (by norm_num) D s (Or.inr (by norm_num)),
    show precisionBits (1/4) (1/40) = 3 by omega]

/-- The overlapping endpoints at r=1/2 and equality at a precision power. -/
theorem half_at_one_eighth (D s : ℕ) : FitsWithClock (1/2) (1/8) D s ↔ D + 2 ≤ s := by
  have prec (n : ℕ) := precisionBits_le_iff (r := (1/2 : ℝ)) (ε := (1/8 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) n
  have upper := (prec 2).2 (by norm_num)
  have lower : ¬ precisionBits (1/2) (1/8) ≤ 1 := fun h => by
    have := (prec 1).1 h
    norm_num at this
  rw [fitsWithClock_iff (by norm_num) (by norm_num) (by norm_num) D s (Or.inr (by norm_num)),
    show precisionBits (1/2) (1/8) = 2 by omega]

/-- Outside the fine-error regime the formula can overestimate the minimum.
At its certified tolerance the alternate sampler uses six bits including phase. -/
theorem coarse_counterexample :
    Fits (1/4) (13/32) 8 6 ∧ 8 + precisionBits (1/4) (13/32) = 9 := by
  refine ⟨alternate_sample_fits (by norm_num) (by norm_num) 4 (by norm_num), ?_⟩
  have prec (n : ℕ) := precisionBits_le_iff (r := (1/4 : ℝ)) (ε := (13/32 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) n
  have upper := (prec 1).2 (by norm_num)
  have lower : ¬ precisionBits (1/4) (13/32) ≤ 0 := fun h => by
    have := (prec 0).1 h
    norm_num at this
  omega

end CausalMemory.Binary
