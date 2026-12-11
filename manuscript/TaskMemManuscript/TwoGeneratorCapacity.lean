import TaskMemManuscript.FullPairFibers
import TaskMemManuscript.ClocklessFibers

/-! Bridge from accuracy to the finite two-generator iterate obstruction. -/
namespace TaskMemManuscript.TwoGeneratorCapacity

open Function CausalMemory.Binary
open TaskMemManuscript.BinaryStrideCount

/-- A surjectively labelled reachable subset with a split label occupies every
state when there is room for at most one state beyond the number of labels. -/
theorem split_forces_coverage {M : Type} [Fintype M] (n : ℕ)
    (label : M → Bits n) (reachable : M → Prop)
    (onto : ∀ x, ∃ s, reachable s ∧ label s = x)
    (split : ∃ a b, reachable a ∧ reachable b ∧ label a = label b ∧ a ≠ b)
    (small : Fintype.card M ≤ 2^n + 1) : ∀ s, reachable s := by
  classical
  let e : Bits n → M := fun x => Classical.choose (onto x)
  have he (x : Bits n) : reachable (e x) ∧ label (e x) = x :=
    Classical.choose_spec (onto x)
  obtain ⟨a, b, ha, hb, hab, hne⟩ := split
  have extra : ∃ q, reachable q ∧ ∀ x, q ≠ e x := by
    by_cases h : a = e (label a)
    · refine ⟨b, hb, ?_⟩
      intro x eq
      have ex : x = label a := by
        have := congrArg label eq
        rw [(he x).2, ← hab] at this
        exact this.symm
      subst x
      exact hne (h.trans eq.symm)
    · refine ⟨a, ha, ?_⟩
      intro x eq
      have ex : x = label a := by
        have := congrArg label eq
        rw [(he x).2] at this
        exact this.symm
      subst x
      exact h eq
  obtain ⟨q, hq, hqne⟩ := extra
  let f : Option (Bits n) → M := fun x => x.elim q e
  have inj : Injective f := by
    intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact False.elim (hqne y h)
    | some x =>
      cases y with
      | none => exact False.elim (hqne x h.symm)
      | some y =>
        have : x = y := by
          have hl := congrArg label h
          simpa [f, (he x).2, (he y).2] using hl
        simp [this]
  have card : Fintype.card (Option (Bits n)) = Fintype.card M := by
    have lower := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_option, Bits, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at lower ⊢
    omega
  have surj : Surjective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, card⟩ |>.2
  intro s
  obtain ⟨x, rfl⟩ := surj s
  cases x with
  | none => exact hq
  | some x => exact (he x).1

/-- At width two, the odd step out of each extreme pair needs a different
additional state because the age-one targets lie on opposite sides of the gap. -/
theorem singleton_depth_two {M : Type} [Fintype M] {r ε : ℝ}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (gap : 2*ε < 1-2*r^2)
    (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate r ε 2 (List.foldr push initial) read)
    (singleton : ∀ h h' : List Bool, 2 ≤ h.length → 2 ≤ h'.length →
      register 2 h = register 2 h' →
      (repeatBlocks 2 h).foldr push initial = (repeatBlocks 2 h').foldr push initial) :
    6 ≤ Fintype.card M := by
  let s (a b : Bool) := (repeatBlocks 2 [a,b]).foldr push initial
  have inj (a b c d : Bool) (h : s a b = s c d) : a = c ∧ b = d := by
    have hl (a b : Bool) (i : Fin 2) :=
      accurate_block_label 2 2 (by decide) hr hr1 gap _ read good [a,b] (by simp) i
    constructor
    · exact (hl a b 0).symm.trans ((congrArg (fun m => decide (1/2 < read m 0)) h).trans (hl c d 0))
    · exact (hl a b 1).symm.trans ((congrArg (fun m => decide (1/2 < read m 2)) h).trans (hl c d 1))
  have square (a b c : Bool) : push a (push a (s b c)) = s a b := by
    apply singleton [a,b,c] [a,b] (by simp) (by simp)
    funext i
    fin_cases i <;> rfl
  let A := s false false
  let B := s true false
  let C := s false true
  let D := s true true
  have ab : A ≠ B := fun h => Bool.false_ne_true (inj _ _ _ _ h).1
  have ac : A ≠ C := fun h => Bool.false_ne_true (inj _ _ _ _ h).2
  have ad : A ≠ D := fun h => Bool.false_ne_true (inj _ _ _ _ h).1
  have bc : B ≠ C := fun h => Bool.false_ne_true (inj _ _ _ _ h).1.symm
  have bd : B ≠ D := fun h => Bool.false_ne_true (inj _ _ _ _ h).2
  have cd : C ≠ D := fun h => Bool.false_ne_true (inj _ _ _ _ h).1
  have z0 : push false (push false A) = A := square false false false
  have z1 : push false (push false B) = C := square false true false
  have z2 : push false (push false C) = A := square false false true
  have z3 : push false (push false D) = C := square false true true
  have o0 : push true (push true A) = B := square true false false
  have o1 : push true (push true B) = D := square true true false
  have o2 : push true (push true C) = B := square true false true
  have o3 : push true (push true D) = D := square true true true
  let x := push false D
  let y := push true A
  have xa : x ≠ A := by dsimp [x]; grind
  have xb : x ≠ B := by dsimp [x]; grind
  have xc : x ≠ C := by dsimp [x]; grind
  have xd : x ≠ D := by dsimp [x]; grind
  have ya : y ≠ A := by dsimp [y]; grind
  have yb : y ≠ B := by dsimp [y]; grind
  have yc : y ≠ C := by dsimp [y]; grind
  have yd : y ≠ D := by dsimp [y]; grind
  have xy : x ≠ y := ClocklessFibers.age_one_separates hr hr1 gap (by decide : 1 ≤ 2)
    (List.foldr push initial) read good [true,true] [false,false]
  let f : Fin 6 → M := ![A,B,C,D,x,y]
  have hf : Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, Fin.isValue]
  simpa using Fintype.card_le_of_injective f hf

/-- Every block word occurs. At most one extra state would force either the
singleton obstruction or both global iterate laws on the entire machine. -/
theorem accurate_stride_lower {M : Type} [Fintype M] {r ε : ℝ}
    (n L : ℕ) (hn : 2 ≤ n) (hL : 2 ≤ L) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (gap : 2*ε < 1-2*r^L)
    (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate r ε ((n-1)*L) (List.foldr push initial) read) :
    2^n + 2 ≤ Fintype.card M := by
  classical
  let state (h : List Bool) := (repeatBlocks L h).foldr push initial
  let label (s : M) : Bits n := fun i => decide (1/2 < read s (i.val*L))
  have recover (h : List Bool) (len : n ≤ h.length) : label (state h) = register n h := by
    funext i
    exact accurate_block_label n L (by omega) hr hr1 gap _ read good h len i
  have reg (x : Bits n) : register n (List.ofFn x) = x := by
    funext i
    simp only [register, List.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]
  let reachable (s : M) : Prop := ∃ h : List Bool, n ≤ h.length ∧ state h = s
  have onto : ∀ x, ∃ s, reachable s ∧ label s = x := by
    intro x
    exact ⟨state (List.ofFn x), ⟨List.ofFn x, by simp, rfl⟩,
      (recover _ (by simp)).trans (reg x)⟩
  by_cases singleton : ∀ h h' : List Bool, n ≤ h.length → n ≤ h'.length →
      register n h = register n h' → state h = state h'
  · by_cases small : n = 2 ∧ L = 2
    · obtain ⟨rfl, rfl⟩ := small
      exact singleton_depth_two hr hr1 gap initial push read good singleton
    have lower := accurate_singleton_stride_lower n L hn hL hr hr1 gap
      initial push read good singleton
    have extra : 2 ≤ (L-1)*(2^(n-1)-1) := by
      by_cases h : n = 2
      · subst n
        norm_num
        omega
      · have powbound := Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 ≤ n-1 by omega)
        exact le_trans (by decide : 2 ≤ 1*3) (Nat.mul_le_mul (by omega) (by omega))
    omega
  · have split : ∃ a b, reachable a ∧ reachable b ∧ label a = label b ∧ a ≠ b := by
      push Not at singleton
      obtain ⟨h, h', lh, lh', eq, ne⟩ := singleton
      exact ⟨state h, state h', ⟨h, lh, rfl⟩, ⟨h', lh', rfl⟩,
        (recover h lh).trans (eq.trans (recover h' lh').symm), ne⟩
    by_contra no
    have small : Fintype.card M ≤ 2^n + 1 := by omega
    have coverage := split_forces_coverage n label reachable onto split small
    have shift_register (b : Bool) (h : List Bool) : register n (b :: h) = shift b (register n h) := by
      rw [← register_is_causal n (b :: h), List.foldr_cons, register_is_causal]
    have iter (b : Bool) (k : ℕ) (s : M) :
        (List.replicate k b).foldr push s = ((push b)^[k]) s := by
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ, ih, Function.iterate_succ_apply']
    have block (b : Bool) (s : M) : label (((push b)^[L]) s) = shift b (label s) := by
      obtain ⟨h, lh, rfl⟩ := coverage s
      have step : state (b :: h) = ((push b)^[L]) (state h) := by
        simp only [state, repeatBlocks, List.foldr_append, iter]
      rw [← step, recover (b :: h) (by simp; omega), shift_register, recover h lh]
    have allLabels : Surjective label := by
      intro x
      obtain ⟨s, _, hs⟩ := onto x
      exact ⟨s, hs⟩
    exact no (FullPairFibers.full_stride_lower hn label allLabels push L hL block)

theorem accurate_two_generator_lower {M : Type} [Fintype M] {r ε : ℝ}
    (n : ℕ) (hn : 2 ≤ n) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (gap : 2*ε < 1-2*r^2)
    (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate r ε ((n-1)*2) (List.foldr push initial) read) :
    2^n + 2 ≤ Fintype.card M :=
  accurate_stride_lower n 2 hn (by decide) hr hr1 gap initial push read good

/-- At horizon eight, quarter decay and tolerance 13/32 require at least 34 states. -/
theorem quarter_two_generator_lower {M : Type} [Fintype M]
    (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate (1/4) (13/32) 8 (List.foldr push initial) read) :
    34 ≤ Fintype.card M := by
  have h := accurate_two_generator_lower 5 (by omega)
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num : (1/4 : ℝ) ≤ 1)
    (by norm_num : 2*(13/32 : ℝ) < 1-2*(1/4 : ℝ)^2)
    initial push read (by simpa using good)
  norm_num at h ⊢
  exact h

#print axioms split_forces_coverage
#print axioms accurate_stride_lower
#print axioms accurate_two_generator_lower
#print axioms quarter_two_generator_lower
end TaskMemManuscript.TwoGeneratorCapacity
