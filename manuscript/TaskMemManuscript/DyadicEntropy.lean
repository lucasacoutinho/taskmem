import TaskMemManuscript.EntropyWindowConverse

namespace TaskMemManuscript.DyadicEntropy

/-- A checked entropy bracket for any target and any root in the increasing half. -/
theorem entropy_bracket {L lo hi : ℕ} (hL : 0 < L) (hlohi : lo ≤ hi)
    (hhi : 2 * hi ≤ L) (p target : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2)
    (hp : Real.binEntropy p = target)
    (hlo : Real.binEntropy ((lo : ℝ) / L) ≤ target)
    (hup : target ≤ Real.binEntropy ((hi : ℝ) / L)) :
    (lo : ℝ) / L ≤ p ∧ p ≤ (hi : ℝ) / L := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hhi' : (2 : ℝ) * hi ≤ L := by exact_mod_cast hhi
  have hlohi' : (lo : ℝ) ≤ hi := by exact_mod_cast hlohi
  have hhi1 : (hi : ℝ) / L ≤ 1/2 := by
    apply (div_le_iff₀ hLp).2
    linarith
  have hlo1 : (lo : ℝ) / L ≤ 1/2 := by
    have : (lo : ℝ) / L ≤ (hi : ℝ) / L := div_le_div_of_nonneg_right hlohi' hLp.le
    linarith
  have hlo0 : 0 ≤ (lo : ℝ) / L := by positivity
  have hhi0 : 0 ≤ (hi : ℝ) / L := by positivity
  constructor
  · by_contra h
    have hs := Real.binEntropy_strictMonoOn ⟨hp0, by simpa using hp1⟩
      ⟨hlo0, by simpa using hlo1⟩ (lt_of_not_ge h)
    linarith
  · by_contra h
    have hs := Real.binEntropy_strictMonoOn ⟨hhi0, by simpa using hhi1⟩
      ⟨hp0, by simpa using hp1⟩ (lt_of_not_ge h)
    linarith

/-- The public integer comparison is exactly the entropy threshold test. -/
theorem integer_test {b k n S : ℕ} (hb : 1 ≤ b) (hk0 : 0 < k)
    (hk : k < 2^b) (hn : 0 < n) (_hS : S < n) :
    Real.binEntropy ((k : ℝ) / (2^b : ℕ)) ≤ (1 - (S : ℝ)/n) * Real.log 2 ↔
      2 ^ ((2^b) * (n * (b-1) + S)) ≤
        (k^k * (2^b-k)^(2^b-k))^n := by
  let L : ℕ := 2^b
  have hL : 0 < L := by dsimp [L]; positivity
  have hkL : k < L := hk
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hkp : (0 : ℝ) < k := by exact_mod_cast hk0
  have hsubp : (0 : ℝ) < (L-k : ℕ) := by exact_mod_cast (Nat.sub_pos_of_lt hkL)
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : ((L-k : ℕ) : ℝ) = (L : ℝ) - k := by rw [Nat.cast_sub hkL.le]
  have hbsub : ((b-1 : ℕ) : ℝ) = (b : ℝ) - 1 := by rw [Nat.cast_sub hb]; norm_num
  have hlogL : Real.log (L : ℝ) = (b : ℝ) * Real.log 2 := by
    simp [L, Real.log_pow]
  have hq : 1 - (k : ℝ)/L = ((L-k : ℕ) : ℝ)/L := by
    rw [hsub]
    field_simp
  have he : (L : ℝ) * Real.binEntropy ((k : ℝ)/L) =
      (L : ℝ) * Real.log L - (k : ℝ) * Real.log k -
        ((L-k : ℕ) : ℝ) * Real.log (L-k : ℕ) := by
    rw [Real.binEntropy, hq, Real.log_inv, Real.log_inv,
      Real.log_div (ne_of_gt hkp) (ne_of_gt hLp),
      Real.log_div (ne_of_gt hsubp) (ne_of_gt hLp)]
    rw [hsub]
    field_simp
    ring
  have hleft : (0 : ℝ) < (2 : ℝ)^ (L * (n * (b-1) + S)) := by positivity
  have hright : (0 : ℝ) < ((k : ℝ)^k * ((L-k : ℕ) : ℝ)^(L-k))^n := by positivity
  have hlogs : Real.log ((2 : ℝ)^ (L * (n * (b-1) + S))) ≤
      Real.log (((k : ℝ)^k * ((L-k : ℕ) : ℝ)^(L-k))^n) ↔
      Real.binEntropy ((k : ℝ)/L) ≤ (1 - (S : ℝ)/n) * Real.log 2 := by
    rw [Real.log_pow, Real.log_pow,
      Real.log_mul (ne_of_gt (pow_pos hkp _)) (ne_of_gt (pow_pos hsubp _)),
      Real.log_pow, Real.log_pow]
    push_cast
    rw [hbsub]
    have hh := he
    rw [hlogL] at hh
    constructor <;> intro h
    · have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (L : ℝ) * n by positivity)
      have hi : (L : ℝ) * n * Real.binEntropy ((k : ℝ)/L) ≤
          (L : ℝ) * n * ((1 - (S : ℝ)/n) * Real.log 2) := by
        field_simp at h' ⊢
        nlinarith
      exact le_of_mul_le_mul_left hi (mul_pos hLp hnp)
    · have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (L : ℝ) * n by positivity)
      field_simp at h'
      nlinarith
  have hc : Real.binEntropy ((k : ℝ)/L) ≤ (1 - (S : ℝ)/n) * Real.log 2 ↔
      2 ^ (L * (n * (b-1) + S)) ≤ (k^k * (L-k)^(L-k))^n := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    exact hlogs.symm.trans (Real.log_le_log_iff hleft hright)
  exact hc

/-- An integer-tested lower endpoint and an entropy-tested upper endpoint bracket the root. -/
theorem integer_bracket {b lo hi n S : ℕ} (hb : 1 ≤ b) (hlo0 : 0 < lo)
    (hlohi : lo ≤ hi) (hhi : 2 * hi ≤ 2^b) (hn : 0 < n) (hS : S < n)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2)
    (hp : Real.binEntropy p = (1 - (S : ℝ)/n) * Real.log 2)
    (hlower : 2 ^ ((2^b) * (n * (b-1) + S)) ≤
      (lo^lo * (2^b-lo)^(2^b-lo))^n)
    (hupper : (1 - (S : ℝ)/n) * Real.log 2 ≤
      Real.binEntropy ((hi : ℝ)/(2^b : ℕ))) :
    (lo : ℝ)/(2^b : ℕ) ≤ p ∧ p ≤ (hi : ℝ)/(2^b : ℕ) := by
  have hL : 0 < 2^b := by positivity
  have hlo : lo < 2^b := by omega
  exact entropy_bracket hL hlohi hhi p _ hp0 hp1 hp
    ((integer_test hb hlo0 hlo hn hS).2 hlower) hupper

/-- The entropy root at zero target is exactly zero on the increasing half. -/
theorem root_at_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2)
    (hp : Real.binEntropy p = 0) : p = 0 := by
  by_contra h
  have hp' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h)
  have hs := Real.binEntropy_strictMonoOn ⟨le_rfl, by norm_num⟩
    ⟨hp0, by simpa using hp1⟩ hp'
  simp only [Real.binEntropy_zero] at hs
  linarith

/-- The entropy root at full target is exactly one half on the increasing half. -/
theorem root_at_capacity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1/2)
    (hp : Real.binEntropy p = Real.log 2) : p = 1/2 := by
  by_contra h
  have hp' : p < 1/2 := lt_of_le_of_ne hp1 h
  have hs := Real.binEntropy_strictMonoOn ⟨hp0, by simpa using hp1⟩
    ⟨by norm_num, le_rfl⟩ (by simpa using hp')
  have hc : Real.binEntropy (1/2) = Real.log 2 := by
    simp [one_div]
  linarith

/-- Continuity supplies the inverse-entropy root, including both endpoints. -/
theorem root_exists {target : ℝ} (hzero : 0 ≤ target) (hmax : target ≤ Real.log 2) :
    ∃ p ∈ Set.Icc (0 : ℝ) (1/2), Real.binEntropy p = target := by
  apply intermediate_value_Icc (by norm_num) Real.binEntropy_continuous.continuousOn
  simpa [one_div] using And.intro hzero hmax

/-- An integer-tested dyadic probability gives an unconditional lower bound
for the finite encoder's uniform-age MSE. -/
theorem certified_mse {b k t n S : ℕ} {R M : Type} [Fintype R] [Fintype M]
    (e : StochasticRecall.RealExperiment t n R M) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (hn : 0 < n) (hnt : n ≤ t) (hc : Fintype.card M ≤ 2^S) (hS : S < n)
    (hb : 1 ≤ b) (hk : 2*k ≤ 2^b)
    (tested : 2^((2^b)*(n*(b-1)+S)) ≤ (k^k*(2^b-k)^(2^b-k))^n) :
    (1-r)^2 * ((k : ℝ)/(2^b : ℕ)) / 2 ≤ StochasticRecall.realMeanRisk r e := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ratio : (S : ℝ)/n ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hS.le)
  have r0 : 0 ≤ 1 - (S : ℝ)/n := sub_nonneg.mpr ratio
  have r1 : 1 - (S : ℝ)/n ≤ 1 := sub_le_self _ (by positivity)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨p, ⟨hp0,hp1⟩, hp⟩ := root_exists (mul_nonneg r0 hlog)
    (by simpa using mul_le_mul_of_nonneg_right r1 hlog)
  have hL : 0 < 2^b := by positivity
  have hkp : (k : ℝ)/(2^b : ℕ) ≤ p := by
    by_cases hz : k = 0
    · simpa [hz] using hp0
    have mid : (k : ℝ)/(2^b : ℕ) ≤ 1/2 := by
      apply (div_le_iff₀ (by exact_mod_cast hL)).2
      have h : (2 : ℝ) * k ≤ ((2^b : ℕ) : ℝ) := by exact_mod_cast hk
      linarith
    have lower := (integer_test hb (Nat.pos_of_ne_zero hz) (show k < 2^b by omega) hn hS).2 tested
    by_contra! less
    have strict := Real.binEntropy_strictMonoOn ⟨hp0, by simpa using hp1⟩
      ⟨by positivity, by simpa using mid⟩ less
    linarith
  have bound := EntropyWindowConverse.uniform_age_mse_converse t n S R M e r p
    hn hnt hc hr0 hr1 hp0 hp1 (by simpa [max_eq_right r0] using hp)
  exact le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hkp (sq_nonneg (1-r))) (by norm_num)) bound

#print axioms root_exists
#print axioms certified_mse
#print axioms entropy_bracket
#print axioms integer_test
#print axioms integer_bracket
#print axioms root_at_zero
#print axioms root_at_capacity
end TaskMemManuscript.DyadicEntropy
