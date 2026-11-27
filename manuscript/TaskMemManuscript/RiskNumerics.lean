import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

namespace TaskMemManuscript.RiskNumerics

def floorRoot (n d s : ℕ) : ℕ := Nat.sqrt (n * s^2 / d)
def ceilRoot (n d s : ℕ) : ℕ :=
  let f := floorRoot n d s
  f + if f^2 * d < n * s^2 then 1 else 0

theorem floor_bounds (n d s : ℕ) (hd : 0 < d) :
    (floorRoot n d s)^2 * d ≤ n*s^2 ∧ n*s^2 < (floorRoot n d s + 1)^2*d := by
  let f := floorRoot n d s
  have h₁ : f^2 ≤ n*s^2 / d := Nat.sqrt_le' _
  have h₂ : n*s^2 / d < (f+1)^2 := Nat.lt_succ_sqrt' _
  exact ⟨(Nat.le_div_iff_mul_le hd).mp h₁, (Nat.div_lt_iff_lt_mul hd).mp h₂⟩

theorem ceil_bounds (n d s : ℕ) (hd : 0 < d) :
    n*s^2 ≤ (ceilRoot n d s)^2*d ∧ ceilRoot n d s ≤ floorRoot n d s + 1 := by
  have ⟨h₁,h₂⟩ := floor_bounds n d s hd
  dsimp only [ceilRoot]
  split
  next h => exact ⟨by omega, le_rfl⟩
  next h => simp only [Nat.add_zero]; exact ⟨by omega, by omega⟩

def rootUpper (n d s : ℕ) : ℚ := (ceilRoot n d s : ℚ) / s

theorem root_upper_bounds (n d s : ℕ) (hd : 0 < d) (hs : 0 < s) :
    Real.sqrt ((n : ℝ) / d) ≤ (rootUpper n d s : ℝ) ∧
      (rootUpper n d s : ℝ) ≤ Real.sqrt ((n : ℝ) / d) + 1 / s := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hf : ((floorRoot n d s : ℝ)^2) * d ≤ (n : ℝ) * (s : ℝ)^2 := by
    exact_mod_cast (floor_bounds n d s hd).1
  have hc : (n : ℝ) * (s : ℝ)^2 ≤ ((ceilRoot n d s : ℝ)^2) * d := by
    exact_mod_cast (ceil_bounds n d s hd).1
  have hf' : (floorRoot n d s : ℝ) / s ≤ Real.sqrt ((n : ℝ) / d) := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [div_pow, div_le_div_iff₀ (pow_pos hs' _) hd']
    nlinarith
  have hc' : Real.sqrt ((n : ℝ) / d) ≤ (ceilRoot n d s : ℝ) / s := by
    apply Real.sqrt_le_left (by positivity) |>.mpr
    rw [div_pow, div_le_div_iff₀ hd' (pow_pos hs' _)]
    nlinarith
  have hceil : ceilRoot n d s ≤ floorRoot n d s + 1 := by
    dsimp [ceilRoot]; split <;> omega
  have hceil' : (ceilRoot n d s : ℝ) ≤ (floorRoot n d s : ℝ) + 1 := by exact_mod_cast hceil
  have hz : (rootUpper n d s : ℝ) = (ceilRoot n d s : ℝ) / s := by
    simp [rootUpper]
  rw [hz]
  constructor
  · exact hc'
  · have hdiv := (div_le_div_iff_of_pos_right hs').mpr hceil'
    rw [add_div] at hdiv
    linarith

theorem root_upper_precision (n d s : ℕ) (hd : 0 < d) (hs : 0 < s) :
    (rootUpper n d s : ℝ) < Real.sqrt ((n : ℝ) / d) + 1 / s := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hz : (rootUpper n d s : ℝ) = (ceilRoot n d s : ℝ) / s := by simp [rootUpper]
  by_cases h : (floorRoot n d s)^2 * d < n*s^2
  · have h' : ((floorRoot n d s : ℝ)^2) * d < (n : ℝ) * (s : ℝ)^2 := by
      exact_mod_cast h
    have hf : (floorRoot n d s : ℝ) / s < Real.sqrt ((n : ℝ) / d) := by
      apply (Real.lt_sqrt (by positivity)).mpr
      rw [div_pow, div_lt_div_iff₀ (pow_pos hs' _) hd']
      nlinarith
    have hc : ceilRoot n d s = floorRoot n d s + 1 := by simp [ceilRoot, h]
    rw [hz, hc, Nat.cast_add, Nat.cast_one, add_div]
    linarith
  · have hc : ceilRoot n d s = floorRoot n d s := by simp [ceilRoot, h]
    have hstep : (0 : ℝ) < 1 / s := by positivity
    have hf : (floorRoot n d s : ℝ) / s ≤ Real.sqrt ((n : ℝ) / d) := by
      have hn := (floor_bounds n d s hd).1
      have hn' : ((floorRoot n d s : ℝ)^2) * d ≤ (n : ℝ) * (s : ℝ)^2 := by exact_mod_cast hn
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      rw [div_pow, div_le_div_iff₀ (pow_pos hs' _) hd']
      nlinarith
    rw [hz, hc]
    linarith

theorem log_two_bound : Real.log 2 ≤ (7/10 : ℝ) := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢
  linarith

theorem log_upper (q : ℝ) (e : ℕ) (hq : 0 < q) :
    Real.log q ≤ (e : ℝ) * (7/10) + q / 2^e - 1 := by
  have hp : (0 : ℝ) < 2^e := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp), Real.log_pow] at h
  have hmul : (e : ℝ) * Real.log 2 ≤ (e : ℝ) * (7/10) :=
    mul_le_mul_of_nonneg_left log_two_bound (Nat.cast_nonneg _)
  linarith

/-- Python uses this fixed denominator for its upward-rounded square root. -/
def rootScale : ℕ := 2^40

def riskRootUpper (n d : ℕ) : ℚ := rootUpper n d rootScale

theorem risk_root_upper (n d : ℕ) (hd : 0 < d) :
    Real.sqrt ((n : ℝ) / d) ≤ (riskRootUpper n d : ℝ) ∧
      (riskRootUpper n d : ℝ) ≤ Real.sqrt ((n : ℝ) / d) + 1 / (2:ℝ)^40 := by
  simpa only [riskRootUpper, rootScale, Nat.cast_pow, Nat.cast_ofNat] using
    root_upper_bounds n d rootScale hd (by norm_num [rootScale])

/-- Arithmetic after the exponent has been selected. -/
def logUpper (q : ℚ) (e : ℕ) : ℚ := e * (7/10) + q / 2^e - 1

theorem rational_log_upper (q : ℚ) (e : ℕ) (hq : 0 < q) :
    Real.log (q : ℝ) ≤ (logUpper q e : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simpa [logUpper] using log_upper (q : ℝ) e hq'

/-- Binary length of a positive natural, expressed through floor log base two. -/
def bitLength (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log2 n + 1

def reducedExponent (n d : ℕ) : ℕ :=
  let candidate := bitLength n - bitLength d
  if d * 2^candidate > n then candidate - 1 else candidate

def riskLogUpper (n d : ℕ) : ℚ :=
  logUpper ((n : ℚ) / d) (reducedExponent n d)

theorem risk_log_upper (n d : ℕ) (hd : 0 < d) (hnd : d ≤ n) :
    Real.log ((n : ℝ) / d) ≤ (riskLogUpper n d : ℝ) := by
  have hn : 0 < n := lt_of_lt_of_le hd hnd
  have hq : (0 : ℚ) < (n : ℚ) / d := by positivity
  have h := rational_log_upper ((n : ℚ) / d) (reducedExponent n d) hq
  simpa only [riskLogUpper, Rat.cast_div, Rat.cast_natCast] using h

example : reducedExponent 4 3 = 0 := by decide
example : reducedExponent 2 1 = 1 := by decide
example : riskLogUpper 1 1 = 0 := by norm_num [riskLogUpper, logUpper, reducedExponent, bitLength]

/-- If n/d represents the rational radicand, the rounded value bounds the
ideal confidence radius. The representation equality is an input relation. -/
theorem confidence_radius_upper (q : ℚ) (e n d : ℕ) (w : ℝ)
    (hq : 1 ≤ q) (hw : 0 ≤ w) (hd : 0 < d)
    (hrad : (n : ℝ) / d = w * (logUpper q e : ℝ) / 2) :
    Real.sqrt (w * Real.log (q : ℝ) / 2) ≤ (riskRootUpper n d : ℝ) := by
  have hqpos : 0 < q := by linarith
  have hl := rational_log_upper q e hqpos
  have hmul : w * Real.log (q : ℝ) / 2 ≤ w * (logUpper q e : ℝ) / 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl hw) (by norm_num)
  exact (Real.sqrt_le_sqrt (hrad ▸ hmul)).trans (risk_root_upper n d hd).1

example : rootUpper 4 9 3 = 2 / 3 := by
  have h : Nat.sqrt 4 = 2 := (Nat.eq_sqrt'.mpr (by norm_num)).symm
  norm_num [rootUpper, ceilRoot, floorRoot, h]
example : rootUpper 1 16 2 = 1 / 2 := by
  norm_num [rootUpper, ceilRoot, floorRoot]
example : rootUpper 2 3 2 = 1 := by
  norm_num [rootUpper, ceilRoot, floorRoot, Nat.sqrt_two]
example : logUpper 1 0 = 0 := by norm_num [logUpper]

example : riskRootUpper 1 1 = 1 := by
  have h : Nat.sqrt (2^80) = 2^40 := by
    apply (Nat.eq_sqrt'.mpr ?_).symm
    constructor <;> norm_num
  norm_num [riskRootUpper, rootUpper, ceilRoot, floorRoot, rootScale, h]

example : riskRootUpper 1 4 = 1 / 2 := by
  have h : Nat.sqrt (2^78) = 2^39 := by
    apply (Nat.eq_sqrt'.mpr ?_).symm
    constructor <;> norm_num
  norm_num [riskRootUpper, rootUpper, ceilRoot, floorRoot, rootScale, h]

#print axioms floor_bounds
#print axioms ceil_bounds
#print axioms root_upper_bounds
#print axioms root_upper_precision
#print axioms log_two_bound
#print axioms log_upper
#print axioms risk_root_upper
#print axioms rational_log_upper
#print axioms risk_log_upper
#print axioms confidence_radius_upper
end TaskMemManuscript.RiskNumerics
