import TaskMemManuscript.ConditionalEntropy

/-! Entropy splitting for the finite source cells, in natural logarithm units. -/
namespace TaskMemManuscript.HistoryEntropyChain

open scoped BigOperators
open TaskMemManuscript.StochasticRecall

/-- Splitting a nonnegative mass into two children adds exactly the parent's
mass times the binary entropy of the conditional probability. Zero-mass
parents are included. -/
theorem entropy_split (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog a + Real.negMulLog b =
      Real.negMulLog (a+b) + (a+b) * Real.binEntropy (b/(a+b)) := by
  by_cases hz : a+b = 0
  · have hza : a = 0 := by linarith
    have hzb : b = 0 := by linarith
    simp [hza, hzb]
  · have hq : (a+b) * (b/(a+b)) = b := by field_simp
    have hp : (a+b) * (1-b/(a+b)) = a := by field_simp; ring
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hna := congrArg Real.negMulLog hp
    have hnb := congrArg Real.negMulLog hq
    rw [Real.negMulLog_mul] at hna hnb
    rw [← hna, ← hnb]
    ring

/-- The identity applies to the experiment's actual memory and prefix cells;
the encoder seed has already been marginalized by `cellMass`. -/
theorem cell_entropy_split {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) (m : M) (history : Word t) :
    let a := cellMass e i m history false
    let b := cellMass e i m history true
    Real.negMulLog a + Real.negMulLog b =
      Real.negMulLog (a+b) + (a+b) * Real.binEntropy (b/(a+b)) := by
  exact entropy_split _ _ (ConditionalEntropy.cellMass_nonneg e i m history false)
    (ConditionalEntropy.cellMass_nonneg e i m history true)

/-- Replacing the posterior probability by its Bayes error preserves binary
entropy, so the split uses exactly `conditionalError`. -/
theorem cell_entropy_split_error {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) (m : M) (history : Word t) :
    let a := cellMass e i m history false
    let b := cellMass e i m history true
    Real.negMulLog a + Real.negMulLog b =
      Real.negMulLog (a+b) + (a+b) * Real.binEntropy (conditionalError e i m history) := by
  have hs := cell_entropy_split e i m history
  dsimp only at hs ⊢
  unfold conditionalError
  by_cases h : cellMass e i m history true /
      (cellMass e i m history false + cellMass e i m history true) ≤
      1 - cellMass e i m history true /
      (cellMass e i m history false + cellMass e i m history true)
  · simpa [min_eq_left h] using hs
  · simpa [min_eq_right (le_of_not_ge h)] using hs

/-- A cell depends only on the portion of the supplied history before its
queried index. -/
theorem cellMass_history_congr {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) (m : M) (h₁ h₂ : Word t)
    (b : Bool) (h : ∀ k : Fin t, k.val < i.val → h₁ k = h₂ k) :
    cellMass e i m h₁ b = cellMass e i m h₂ b := by
  classical
  unfold cellMass
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro seed _
  have heq : (∀ k : Fin t, k.val < i.val → x k = h₁ k) ↔
      (∀ k : Fin t, k.val < i.val → x k = h₂ k) := by
    constructor
    all_goals intro hh k hk
    · rw [← h k hk]; exact hh k hk
    · rw [h k hk]; exact hh k hk
  split_ifs <;> simp_all only
  all_goals tauto

/-- Consecutive prefix cells refine an actual `cellMass` into its two
children, when the supplied history records the parent bit. -/
theorem cellMass_refine {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i j : Fin t) (m : M) (history : Word t)
    (b : Bool) (hj : j.val = i.val + 1) (hb : history i = b) :
    cellMass e i m history b =
      cellMass e j m history false + cellMass e j m history true := by
  classical
  have hp (x : Word t) :
      (∀ k : Fin t, k.val < j.val → x k = history k) ↔
      (∀ k : Fin t, k.val < i.val → x k = history k) ∧ x i = b := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro k hk
        apply h k
        omega
      · rw [← hb]
        apply h i
        omega
    · rintro ⟨h, hi⟩ k hk
      by_cases hki : k.val < i.val
      · exact h k hki
      · have hki' : k = i := Fin.ext (by omega)
        subst k
        simpa [hb] using hi
  unfold cellMass
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro seed _
  cases hx : x j <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    and_false, and_true, ite_false, zero_add, add_zero]
  all_goals
    split_ifs with h₁ h₂ <;> simp_all only <;> tauto

/-- At the first source position the two cells partition the encoder-output
mass, because the preceding history is empty. -/
theorem first_cells_sum_memoryMass {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) (m : M) (history : Word t)
    (hi : i.val = 0) :
    cellMass e i m history false + cellMass e i m history true =
      ConditionalEntropy.memoryMass e m := by
  classical
  unfold cellMass ConditionalEntropy.memoryMass
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro seed _
  have hp : ∀ k : Fin t, k.val < i.val → x k = history k := by
    intro k hk
    omega
  cases hx : x i <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    and_false, and_true, ite_false, zero_add, add_zero]
  all_goals split_ifs <;> simp_all only
  all_goals tauto

/-- A finite binary refinement tree. Leaves hold the finest cell masses. -/
inductive MassTree where
  | leaf (mass : ℝ)
  | branch (left right : MassTree)

noncomputable def MassTree.mass : MassTree → ℝ
  | .leaf a => a
  | .branch l r => l.mass + r.mass

def MassTree.Nonnegative : MassTree → Prop
  | .leaf a => 0 ≤ a
  | .branch l r => l.Nonnegative ∧ r.Nonnegative

noncomputable def MassTree.leafEntropy : MassTree → ℝ
  | .leaf a => Real.negMulLog a
  | .branch l r => l.leafEntropy + r.leafEntropy

noncomputable def MassTree.conditionalEntropy : MassTree → ℝ
  | .leaf _ => 0
  | .branch l r =>
    (l.mass + r.mass) * Real.binEntropy (r.mass / (l.mass + r.mass)) +
      l.conditionalEntropy + r.conditionalEntropy

theorem MassTree.mass_nonneg (tree : MassTree) (h : tree.Nonnegative) :
    0 ≤ tree.mass := by
  induction tree with
  | leaf a => exact h
  | branch l r ihl ihr => exact add_nonneg (ihl h.1) (ihr h.2)

/-- The split identity telescopes down every finite binary refinement tree,
including trees with zero-mass branches. -/
theorem MassTree.entropy_chain (tree : MassTree) (h : tree.Nonnegative) :
    tree.leafEntropy = Real.negMulLog tree.mass + tree.conditionalEntropy := by
  induction tree with
  | leaf a => simp [MassTree.leafEntropy, MassTree.mass, MassTree.conditionalEntropy]
  | branch l r ihl ihr =>
    simp only [MassTree.leafEntropy, MassTree.mass, MassTree.conditionalEntropy]
    rw [ihl h.1, ihr h.2]
    have hs := entropy_split l.mass r.mass (l.mass_nonneg h.1) (r.mass_nonneg h.2)
    linarith

/-- Recursively refine a real experiment's cell, stopping at the last source
position or after `depth` splits. The updated history records the revealed bit. -/
noncomputable def cellTree {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (m : M) :
    ℕ → (i : Fin t) → Word t → Bool → MassTree
  | 0, i, history, b => .leaf (cellMass e i m history b)
  | depth+1, i, history, b =>
    if h : i.val + 1 < t then
      let j : Fin t := ⟨i.val + 1, h⟩
      let history' := Function.update history i b
      .branch (cellTree e m depth j history' false)
        (cellTree e m depth j history' true)
    else .leaf (cellMass e i m history b)

theorem cellTree_mass {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (m : M) (depth : ℕ)
    (i : Fin t) (history : Word t) (b : Bool) :
    (cellTree e m depth i history b).mass = cellMass e i m history b := by
  classical
  induction depth generalizing i history b with
  | zero => rfl
  | succ depth ih =>
    simp only [cellTree]
    split_ifs with h
    · simp only [MassTree.mass, ih]
      have hc : cellMass e i m (Function.update history i b) b =
          cellMass e i m history b := by
        apply cellMass_history_congr
        intro k hk
        exact Function.update_of_ne (show k ≠ i by intro he; subst k; omega) b history
      rw [← hc]
      exact (cellMass_refine e i ⟨i.val + 1, h⟩ m (Function.update history i b) b
        rfl (by simp)).symm
    · rfl

theorem cellTree_nonnegative {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (m : M) (depth : ℕ)
    (i : Fin t) (history : Word t) (b : Bool) :
    (cellTree e m depth i history b).Nonnegative := by
  classical
  induction depth generalizing i history b with
  | zero => exact ConditionalEntropy.cellMass_nonneg e i m history b
  | succ depth ih =>
    simp only [cellTree]
    split_ifs with h
    · exact ⟨ih _ _ _, ih _ _ _⟩
    · exact ConditionalEntropy.cellMass_nonneg e i m history b

/-- The exact telescope instantiated with the experiment's prefix cells. -/
theorem cellTree_entropy_chain {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (m : M) (depth : ℕ)
    (i : Fin t) (history : Word t) (b : Bool) :
    (cellTree e m depth i history b).leafEntropy =
      Real.negMulLog (cellMass e i m history b) +
      (cellTree e m depth i history b).conditionalEntropy := by
  simpa only [cellTree_mass] using
    (MassTree.entropy_chain (cellTree e m depth i history b)
      (cellTree_nonnegative e m depth i history b))

/-- Each internal node of the actual cell tree contributes the weighted
binary entropy of the corresponding existing conditional error. -/
theorem cellTree_conditionalEntropy_succ {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (m : M) (depth : ℕ)
    (i : Fin t) (history : Word t) (b : Bool) (h : i.val + 1 < t) :
    let j : Fin t := ⟨i.val + 1, h⟩
    let hist := Function.update history i b
    let a := cellMass e j m hist false
    let c := cellMass e j m hist true
    (cellTree e m (depth+1) i history b).conditionalEntropy =
      (a+c) * Real.binEntropy (conditionalError e j m hist) +
      (cellTree e m depth j hist false).conditionalEntropy +
      (cellTree e m depth j hist true).conditionalEntropy := by
  classical
  dsimp only
  simp only [cellTree, dite_eq_left h, MassTree.conditionalEntropy, cellTree_mass]
  unfold conditionalError
  let q := cellMass e ⟨i.val + 1, h⟩ m (Function.update history i b) true /
    (cellMass e ⟨i.val + 1, h⟩ m (Function.update history i b) false +
      cellMass e ⟨i.val + 1, h⟩ m (Function.update history i b) true)
  by_cases hq : q ≤ 1-q
  · simp [min_eq_left hq, q]
  · simp [min_eq_right (le_of_not_ge hq), q]

/-- Refinement of one encoder output through consecutive source bits. -/
noncomputable def memoryTree {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (m : M) (depth : ℕ)
    (i : Fin t) (history : Word t) : MassTree :=
  .branch (cellTree e m depth i history false) (cellTree e m depth i history true)

/-- Starting at source position zero, the finite tree telescope has exactly
`memoryMass` at its root. A depth of at least `t-1` reaches the final bit. -/
theorem memoryTree_entropy_chain {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (m : M) (depth : ℕ)
    (i : Fin t) (history : Word t) (hi : i.val = 0) :
    (memoryTree e m depth i history).leafEntropy =
      Real.negMulLog (ConditionalEntropy.memoryMass e m) +
      (memoryTree e m depth i history).conditionalEntropy := by
  have hm : (memoryTree e m depth i history).mass = ConditionalEntropy.memoryMass e m := by
    simp only [memoryTree, MassTree.mass, cellTree_mass]
    exact first_cells_sum_memoryMass e i m history hi
  have hn : (memoryTree e m depth i history).Nonnegative := by
    exact ⟨cellTree_nonnegative e m depth i history false,
      cellTree_nonnegative e m depth i history true⟩
  rw [← hm]
  exact MassTree.entropy_chain _ hn

#print axioms cellTree_conditionalEntropy_succ
#print axioms memoryTree_entropy_chain
#print axioms cellTree_entropy_chain
#print axioms cellTree_mass
#print axioms cellMass_history_congr
#print axioms first_cells_sum_memoryMass
#print axioms cellMass_refine
#print axioms cell_entropy_split_error
#print axioms MassTree.entropy_chain
#print axioms entropy_split
#print axioms cell_entropy_split
end TaskMemManuscript.HistoryEntropyChain
