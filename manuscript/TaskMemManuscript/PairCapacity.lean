import TaskMemManuscript.PairMixed
import TaskMemManuscript.PairPositive
import TaskMemManuscript.PairProjection
import TaskMemManuscript.FoldedSampler

/-!
The exact clockless minimum in the pair band. Each forced letter has a
witnessing history containing an equal input pair. A decoder may choose
either bit on a mixed pair. Restricting the argument to reachable states
ensures every state has a history.
-/
namespace TaskMemManuscript.Pair
open Finset
noncomputable section

namespace System
variable {S : Type} (A : System S) {m k : ℕ} {b : Bool}

theorem maximal_exists (b : Bool) : ∃ k, A.Maximal b k := by
  classical
  let u := (range (A.D+1)).filter (A.seed b)
  have zero : A.seed b 0 := by
    obtain ⟨s, hs⟩ := A.constant b
    exact ⟨s, hs 0 (by omega), fun i _ _ => by omega⟩
  have ne : u.Nonempty := ⟨0, by simp [u, zero]⟩
  let k := u.max' ne
  have hk := mem_filter.mp (u.max'_mem ne)
  refine ⟨k, Nat.le_of_lt_succ (mem_range.mp hk.1), hk.2, ?_⟩
  intro lt yes
  have high : k+1 ∈ u := mem_filter.mpr ⟨mem_range.mpr (by omega), yes⟩
  exact Nat.not_succ_le_self k (le_max' u _ high)

theorem first_exists (h : A.Maximal b 0) (hd : 0 < A.D) :
    ∃ r, A.First b r := by
  classical
  let u := (range (A.D+2)).filter fun i => 2 ≤ i ∧ (i ≤ A.D → A.turn b i)
  have ne : u.Nonempty := ⟨A.D+1, mem_filter.mpr
    ⟨mem_range.mpr (by omega), by omega, fun bad => by omega⟩⟩
  let r := u.min' ne
  have hr := mem_filter.mp (u.min'_mem ne)
  refine ⟨r, hr.2.1, Nat.le_of_lt_succ (mem_range.mp hr.1), hr.2.2, ?_⟩
  intro t hp ht yes
  by_cases eq : t = 1
  · subst t
    obtain ⟨s, hs, he⟩ := yes
    apply h.no hd
    refine ⟨s, hs 0 le_rfl (by omega), ?_⟩
    intro i hi hi'
    simpa [show i = 1 by omega] using he
  have lt : r ≤ A.D+1 := Nat.le_of_lt_succ (mem_range.mp hr.1)
  have mem : t ∈ u := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, fun _ => yes⟩
  exact (Nat.not_le_of_lt ht) (min'_le u _ mem)

variable [Fintype S]

private theorem asymmetric (hd : A.D = 2*m) (hm : 2 ≤ m)
    (hk : A.Maximal b k) (pk : 0 < k) (other : A.Maximal (!b) 0) :
    4*2^m ≤ Fintype.card S + 2 := by
  obtain ⟨r, hr⟩ := A.first_exists other (by omega)
  have ht := A.immediate hk pk
  by_cases h : r = 2
  · subst r
    have hu := hr.yes (by omega)
    have hg := A.first_gap hr (by omega)
    rw [hd, Bool.not_not] at hg
    have big := A.early ht (A.turn_succ hu (by omega) (by omega)) b hm hd.ge
    exact A.mixed_two hd hm hk pk hu (big.trans hg)
  have lo := hr.lo
  have z := A.late_side hd hm ht hr (by omega)
  have u := A.mixed_side hd hm hk
  have count := A.side_sum b
  omega

/-- The switch cases are exhaustive. Neither the encoder nor the decoder
needs to be injective on histories with the same forced bits. -/
theorem packing_lower (hd : A.D = 2*m) (hm : 2 ≤ m) :
    4*2^m ≤ Fintype.card S + 2 := by
  obtain ⟨i, hi⟩ := A.maximal_exists false
  obtain ⟨j, hj⟩ := A.maximal_exists true
  by_cases pi : i = 0
  · subst i
    by_cases pj : j = 0
    · subst j
      obtain ⟨r, hr⟩ := A.first_exists hi (by omega)
      obtain ⟨s, hs⟩ := A.first_exists hj (by omega)
      obtain ⟨c, hc⟩ := A.gap_total hd hm hr
      obtain ⟨d, hd'⟩ := A.gap_total hd hm hs
      have extra := A.bonus hd hm hr hs c d
      have sum := A.side_sum false
      simp only [Bool.not_true, Bool.not_false] at hc hd' sum
      omega
    exact A.asymmetric hd hm hj (by omega) hi
  by_cases pj : j = 0
  · subst j
    exact A.asymmetric hd hm hi (by omega) hj
  exact A.both_positive hd hm hi hj (by omega) (by omega)

end System

open TagBand

variable {S : Type} (initial : S) (step : Bool → S → S)
  {D : ℕ} {tag : S → ℕ → Bool}

abbrev Reach := {s : S // ∃ h : List Bool, h.foldr step initial = s}

private def move (b : Bool) (s : Reach initial step) : Reach initial step :=
  ⟨step b s.val, by
    obtain ⟨h, hh⟩ := s.property
    exact ⟨b :: h, by simp [hh]⟩⟩

private def forcedAt (d : ℕ) (s : Reach initial step) (i : ℕ) (b : Bool) : Prop :=
  i ≤ d ∧ ∃ h : List Bool, h.foldr step initial = s.val ∧
    ∃ t, h.drop i = b :: b :: t

private theorem forced_label (ok : Labels 2 D (List.foldr step initial) tag)
    {s : Reach initial step} {i : ℕ} {b : Bool}
    (f : forcedAt initial step D s i b) : tag s.val i = b := by
  obtain ⟨hi, h, e, t, ht⟩ := f
  have len := congrArg List.length ht
  simp only [List.length_drop, List.length_cons] at len
  have seen := ok h i hi (by omega)
  rw [e, ht] at seen
  symm
  simpa [Seen] using seen

def ofLabels (ok : Labels 2 D (List.foldr step initial) tag) :
    System (Reach initial step) where
  D := D
  F := forcedAt initial step D
  push := move initial step
  unique := fun h g => (forced_label initial step ok h).symm.trans (forced_label initial step ok g)
  shift := by
    rintro s i b ⟨_, h, hh, t, ht⟩ hi c
    exact ⟨by omega, c :: h, by simp [move, hh], t, by simpa using ht⟩
  same := by
    rintro s b ⟨_, h, hh, t, ht⟩
    simp only [List.drop_zero] at ht
    subst h
    exact ⟨by omega, b :: b :: b :: t, congrArg (step b) hh, b :: t, rfl⟩
  pair := by
    intro b s
    obtain ⟨h, hh⟩ := s.property
    exact ⟨by omega, b :: b :: h, by simp [move, hh], h, rfl⟩
  constant := by
    intro b
    let h := List.replicate (D+2) b
    refine ⟨⟨_, h, rfl⟩, fun i hi => ⟨hi, h, rfl, List.replicate (D-i) b, ?_⟩⟩
    dsimp [h]
    rw [List.drop_replicate, show D+2-i = (D-i)+2 by omega,
      List.replicate_succ, List.replicate_succ]

end
end TaskMemManuscript.Pair

namespace TaskMemManuscript.TagBand
open CausalMemory.Binary Pair

/-- Separation alone forces the lower bound for every finite state type.
The other endpoint of the band is required only for the construction. -/
theorem pair_lower {M : Type} [Fintype M] {r ε : ℝ} (m : ℕ) (hm : 1 ≤ m)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (high : 2*ε < 1-2*r^2)
    (init : M) (step : Bool → M → M) (read : M → ℕ → ℝ)
    (acc : Accurate r ε (2*m) (List.foldr step init) read) :
    2^(m+2)-2 ≤ Fintype.card M := by
  by_cases one : m = 1
  · subst m
    exact TwoGeneratorCapacity.accurate_two_generator_lower 2 (by decide)
      hr hr1 high init step read acc
  classical
  obtain ⟨tag, ok⟩ := labels_of_accurate hr hr1 high acc
  let A := ofLabels init step ok
  have pack := A.packing_lower (m := m) rfl (by omega)
  have small := Fintype.card_le_of_injective
    (fun s : Reach init step => s.val) Subtype.val_injective
  rw [pow_add]
  norm_num
  omega

#print axioms pair_lower

/-- Theorem 4.13. The exact clockless state count for the entire separated
pair band at every positive even horizon, with no restriction on fibers. -/
theorem exact_pairs {r ε : ℝ} (m : ℕ) (hm : 1 ≤ m)
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (low : 1-(1-r)*r ≤ 2*ε) (high : 2*ε < 1-2*r^2) :
    HasMachine r ε (2*m) (2^(m+2)-2) ∧
      ∀ K, HasMachine r ε (2*m) K → 2^(m+2)-2 ≤ K := by
  constructor
  · rw [Nat.mul_comm 2 m]
    apply folded_witness m 1 hr hr1 (by simpa using low)
    have h : 0 < (2:ℕ)^m := by positivity
    rw [pow_succ, pow_succ _ (m+1), pow_succ]
    omega
  · rintro K ⟨init, step, read, acc⟩
    simpa using pair_lower m hm hr hr1 high init step read acc

#print axioms exact_pairs

end TaskMemManuscript.TagBand
