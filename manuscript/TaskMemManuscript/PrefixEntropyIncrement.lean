import TaskMemManuscript.PrefixEntropy
import TaskMemManuscript.HistoryEntropyChain
import TaskMemManuscript.StochasticConverseRisk

/-! Adjacent prefix entropy calculations for finite experiments. -/
namespace TaskMemManuscript.PrefixEntropyIncrement
open scoped BigOperators
open TaskMemManuscript.StochasticRecall
open TaskMemManuscript.PrefixEntropy
open TaskMemManuscript.ConditionalEntropy
open TaskMemManuscript.StochasticConverseRisk
open TaskMemManuscript.HistoryEntropyChain

/-- Regroup the actual weighted expectation by memory and input history. -/
theorem bitEntropy_partition {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (i : Fin t) :
    bitEntropy e i = ∑ m : M, ∑ h : Word i.val,
      (cellMass e i m (wordAt i h false) false +
       cellMass e i m (wordAt i h false) true) *
        Real.binEntropy (conditionalError e i m (wordAt i h false)) := by
  classical
  let g : M × Word i.val × Bool → ℝ := fun c =>
    Real.binEntropy (conditionalError e i c.1 (wordAt i c.2.1 false))
  have hp := weighted_partition e i g
  have he : bitEntropy e i =
      (∑ x : Word t, ∑ seed : R, e.seedWeight seed *
        g (sampleCell i e.encode (x, seed))) / (2^t : ℝ) := by
    unfold bitEntropy
    apply congrArg (fun a : ℝ => a / (2^t : ℝ))
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro seed _
    simp only [g, sampleCell]
    rw [error_eq_prefix]
  rw [he, hp]
  simp only [Fintype.sum_bool, g, ← add_mul, add_comm]

/-- The mass of a parent prefix is the sum of its two next-bit cells. -/
theorem prefixMass_parent {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) (m : M) (h : Word i.val) :
    prefixMass e i.val i.isLt.le (h, m) =
      cellMass e i m (wordAt i h false) false +
      cellMass e i m (wordAt i h false) true := by
  classical
  have hh (x : Word t) : takePrefix i.isLt.le x = h ↔
      ∀ k : Fin t, k.val < i.val → x k = wordAt i h false k := by
    change histPrefix i x = h ↔ _
    rw [← prefix_eq_iff, prefix_wordAt]
  unfold prefixMass cellMass
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro seed _
  simp only [hh]
  cases hx : x i <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
    and_false, and_true, ite_false, zero_add, add_zero]

/-- A successor prefix consists precisely of the prior prefix and next bit. -/
theorem prefix_snoc_iff {t : ℕ} (i : Fin t) (x : Word t)
    (h : Word i.val) (b : Bool) :
    takePrefix i.isLt x = Fin.snoc h b ↔ histPrefix i x = h ∧ x i = b := by
  have hi : Fin.init (takePrefix i.isLt x) = histPrefix i x := by
    funext j
    rfl
  have hl : takePrefix i.isLt x (Fin.last i.val) = x i := by rfl
  constructor
  · intro he
    have h1 := congrArg Fin.init he
    have h2 := congrFun he (Fin.last i.val)
    exact ⟨by simpa only [hi, Fin.init_snoc] using h1,
      by simpa only [hl, Fin.snoc_last] using h2⟩
  · rintro ⟨hh, hb⟩
    rw [← Fin.snoc_init_self (takePrefix i.isLt x), hi, hl, hh, hb]

/-- Each successor prefix mass is the corresponding stochastic recall cell. -/
theorem prefixMass_child {t n : ℕ} {R M : Type*} [Fintype R]
    (e : RealExperiment t n R M) (i : Fin t) (m : M) (h : Word i.val) (b : Bool) :
    prefixMass e (i.val+1) i.isLt (Fin.snoc h b, m) =
      cellMass e i m (wordAt i h false) b := by
  classical
  unfold prefixMass cellMass
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro seed _
  have hh : (∀ k : Fin t, k.val < i.val → x k = wordAt i h false k) ↔
      histPrefix i x = h := by rw [← prefix_eq_iff, prefix_wordAt]
  simp only [prefix_snoc_iff, hh]
  split_ifs <;> simp_all only <;> tauto

/-- The successor entropy, reindexed by its parent word and final bit. -/
theorem prefixEntropy_successor {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (i : Fin t) :
    prefixEntropy e (i.val+1) i.isLt =
      ∑ m : M, ∑ h : Word i.val,
        (Real.negMulLog (cellMass e i m (wordAt i h false) false) +
         Real.negMulLog (cellMass e i m (wordAt i h false) true)) := by
  classical
  unfold prefixEntropy finiteEntropy
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  calc
    (∑ w : Word (i.val+1), Real.negMulLog (prefixMass e (i.val+1) i.isLt (w,m))) =
        ∑ b : Bool, ∑ h : Word i.val,
          Real.negMulLog (prefixMass e (i.val+1) i.isLt (Fin.snoc h b,m)) := by
            have he := ((Fin.snocEquiv (fun _ : Fin (i.val+1) => Bool)).sum_comp
                (fun w => Real.negMulLog (prefixMass e (i.val+1) i.isLt (w,m)))).symm
            simp only [Fintype.sum_prod_type] at he
            exact he
    _ = ∑ h : Word i.val, ∑ b : Bool,
          Real.negMulLog (prefixMass e (i.val+1) i.isLt (Fin.snoc h b,m)) := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_bool, prefixMass_child, add_comm]

/-- Exact adjacent entropy increment for the actual finite experiment. -/
theorem bit_increment {t n : ℕ} {R M : Type*} [Fintype R] [Fintype M]
    (e : RealExperiment t n R M) (i : Fin t) :
    bitEntropy e i = prefixEntropy e (i.val+1) i.isLt -
      prefixEntropy e i.val i.isLt.le := by
  classical
  have hp : prefixEntropy e i.val i.isLt.le =
      ∑ m : M, ∑ h : Word i.val,
        Real.negMulLog (cellMass e i m (wordAt i h false) false +
          cellMass e i m (wordAt i h false) true) := by
    unfold prefixEntropy finiteEntropy
    simp only [Fintype.sum_prod_type, prefixMass_parent]
    exact Finset.sum_comm
  have h : prefixEntropy e (i.val+1) i.isLt =
      prefixEntropy e i.val i.isLt.le + bitEntropy e i := by
    rw [prefixEntropy_successor, hp, bitEntropy_partition]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h _
    exact cell_entropy_split_error e i m (wordAt i h false)
  linarith

#print axioms prefixEntropy_successor
#print axioms bit_increment
#print axioms bitEntropy_partition
#print axioms prefixMass_parent
#print axioms prefix_snoc_iff
#print axioms prefixMass_child
end TaskMemManuscript.PrefixEntropyIncrement
