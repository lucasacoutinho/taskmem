import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! Forced letters and separated projections for the clockless pair band. -/
namespace TaskMemManuscript.Pair
open Finset
noncomputable section

/-- Facts about actual homogeneous-pair witnesses at positions 0 through D.
A state may have different witnessing histories at different positions. -/
structure System (S : Type) where
  D : ℕ
  F : S → ℕ → Bool → Prop
  push : Bool → S → S
  unique : ∀ {s i b c}, F s i b → F s i c → b = c
  shift : ∀ {s i b}, F s i b → i < D → ∀ c, F (push c s) (i+1) b
  same : ∀ {s b}, F s 0 b → F (push b s) 0 b
  pair : ∀ b s, F (push b (push b s)) 0 b
  constant : ∀ b, ∃ s, ∀ i, i ≤ D → F s i b

namespace System
variable {S : Type} [Fintype S] (A : System S)

def front (b : Bool) (s : S) := A.F s 0 b
def gap (b : Bool) (s : S) := (∀ c, ¬ A.F s 0 c) ∧ A.F s 1 (!b)
def side (b : Bool) (s : S) := A.front b s ∨ A.gap b s
def forced (s : S) := ∃ b, A.front b s
def run (s : S) (b : Bool) (i n : ℕ) := ∀ j, i ≤ j → j < i+n → A.F s j b
def seed (b : Bool) (k : ℕ) := ∃ s, A.front b s ∧ A.run s (!b) 1 k
def turn (b : Bool) (r : ℕ) := ∃ s, A.run s b 0 r ∧ A.F s r (!b)
structure Maximal (b : Bool) (k : ℕ) : Prop where
  le : k ≤ A.D
  yes : A.seed b k
  no : k < A.D → ¬ A.seed b (k+1)
structure First (b : Bool) (r : ℕ) : Prop where
  lo : 2 ≤ r
  hi : r ≤ A.D+1
  yes : r ≤ A.D → A.turn b r
  no : ∀ t, 1 ≤ t → t < r → ¬ A.turn b t

/-- Only conflicting forced bits survive a common continuation. A gap
can separate states now but need not remain a gap after an input. -/
def clash (n : ℕ) (s t : S) := ∃ i < n, ∃ b, A.F s i b ∧ A.F t i (!b)
def good (n : ℕ) (p : S → Prop) (u : Finset S) :=
  (∀ s ∈ u, p s) ∧ ∀ s ∈ u, ∀ t ∈ u, s ≠ t → A.clash n s t

/- Largest family satisfying p with pairwise conflicts in the first n positions. -/
open scoped Classical in
def cap (n : ℕ) (p : S → Prop) :=
  (univ.filter (A.good n p)).sup Finset.card

open scoped Classical in
def size (p : S → Prop) := (univ.filter p).card

def P (c : Bool) (n : ℕ) := A.cap n (A.front c)

variable {n l : ℕ} {p q z : S → Prop} {b : Bool}

omit [Fintype S] in
theorem immediate {k : ℕ} (h : A.Maximal b k) (hp : 0 < k) : A.turn b 1 := by
  obtain ⟨s, hs, he⟩ := h.yes
  refine ⟨s, ?_, he 1 le_rfl (by omega)⟩
  intro i hi hi'
  rw [show i = 0 by omega]
  exact hs

omit [Fintype S] in
theorem pair_shift {s : S} {i : ℕ} (h : A.F s i b) (hi : i+2 ≤ A.D) (c : Bool) :
    A.F (A.push c (A.push c s)) (i+2) b :=
  A.shift (A.shift h (by omega) c) (by omega) c

omit [Fintype S] in
theorem clash_ne {s t : S} (h : A.clash n s t) : s ≠ t := by
  rintro rfl
  obtain ⟨i, _, c, h₁, h₂⟩ := h
  have := A.unique h₁ h₂
  cases c <;> contradiction

omit [Fintype S] in
theorem clash_rev {s t : S} (h : A.clash n s t) : A.clash n t s := by
  obtain ⟨i, hi, c, h₁, h₂⟩ := h
  exact ⟨i, hi, !c, h₂, by simpa⟩

theorem le_cap {u : Finset S} (h : A.good n p u) : u.card ≤ A.cap n p := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _, h⟩)

theorem witness (n : ℕ) (p : S → Prop) :
    ∃ u, A.good n p u ∧ A.cap n p ≤ u.card := by
  classical
  have empty : A.good n p ∅ := by simp [good]
  obtain ⟨u, hu, top⟩ := exists_max_image (univ.filter (A.good n p)) Finset.card
    ⟨∅, mem_filter.mpr ⟨mem_univ _, empty⟩⟩
  exact ⟨u, (mem_filter.mp hu).2, Finset.sup_le top⟩

theorem cap_mono (h : ∀ s, p s → q s) : A.cap n p ≤ A.cap n q := by
  obtain ⟨u, hu, hi⟩ := A.witness n p
  exact hi.trans (A.le_cap ⟨fun s hs => h s (hu.1 s hs), hu.2⟩)

theorem cap_add (hp : ∀ s, p s → z s) (hq : ∀ s, q s → z s)
    (hc : ∀ s t, p s → q t → A.clash n s t) :
    A.cap n p + A.cap n q ≤ A.cap n z := by
  classical
  obtain ⟨u, hu, hi⟩ := A.witness n p
  obtain ⟨v, hv, hj⟩ := A.witness n q
  have sep : ∀ s ∈ u, ∀ t ∈ v, A.clash n s t :=
    fun s hs t ht => hc s t (hu.1 s hs) (hv.1 t ht)
  have dis : Disjoint u v := disjoint_left.mpr fun {s} hs ht => A.clash_ne (sep s hs s ht) rfl
  apply (Nat.add_le_add hi hj).trans
  rw [← card_union_of_disjoint dis]
  apply A.le_cap
  constructor
  · intro s hs
    exact (mem_union.mp hs).elim (fun h => hp s (hu.1 s h)) (fun h => hq s (hv.1 s h))
  intro s hs t ht ne
  rcases mem_union.mp hs with h | h <;> rcases mem_union.mp ht with g | g
  · exact hu.2 s h t g ne
  · exact sep s h t g
  · exact A.clash_rev (sep t g s h)
  · exact hv.2 s h t g ne

theorem cap_one (h : ∃ s, p s) : 1 ≤ A.cap n p := by
  obtain ⟨s, hs⟩ := h
  have hg : A.good n p {s} := by simp [good, hs]
  simpa using A.le_cap hg

theorem cap_map (f : S → S) (hp : ∀ s, p s → q (f s))
    (hc : ∀ s t, A.clash n s t → A.clash l (f s) (f t)) :
    A.cap n p ≤ A.cap l q := by
  classical
  obtain ⟨u, hu, hi⟩ := A.witness n p
  have inj : Set.InjOn f ↑u := by
    intro s hs t ht e
    exact by_contra fun ne => A.clash_ne (hc s t (hu.2 s hs t ht ne)) e
  apply hi.trans
  rw [← card_image_of_injOn inj]
  apply A.le_cap
  constructor
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hs
    exact hp t (hu.1 t ht)
  intro s hs t ht ne
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
  obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
  exact hc x y (hu.2 x hx y hy (fun e => ne (congrArg f e)))

theorem cap_size (n : ℕ) (p : S → Prop) : A.cap n p ≤ size p := by
  classical
  obtain ⟨u, hu, hi⟩ := A.witness n p
  exact hi.trans (card_le_card fun s hs => mem_filter.mpr ⟨mem_univ _, hu.1 s hs⟩)

theorem size_mono (h : ∀ s, p s → q s) : size p ≤ size q := by
  classical
  exact card_le_card fun s hs => mem_filter.mpr ⟨mem_univ _, h s (mem_filter.mp hs).2⟩

theorem size_add (hp : ∀ s, p s → z s) (hq : ∀ s, q s → z s)
    (hc : ∀ s, p s → q s → False) : size p + size q ≤ size z := by
  classical
  have dis : Disjoint (univ.filter p) (univ.filter q) :=
    disjoint_left.mpr fun {s} h k => hc s (mem_filter.mp h).2 (mem_filter.mp k).2
  unfold size
  rw [← card_union_of_disjoint dis]
  apply card_le_card
  intro s hs
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact (mem_union.mp hs).elim (fun h => hp s (mem_filter.mp h).2)
    (fun h => hq s (mem_filter.mp h).2)

omit [Fintype S] in
theorem clash_push {s t : S} (h : A.clash n s t) (hn : n ≤ A.D) (c : Bool) :
    A.clash (n+1) (A.push c s) (A.push c t) := by
  obtain ⟨i, hi, d, hs, ht⟩ := h
  exact ⟨i+1, by omega, d, A.shift hs (by omega) c, A.shift ht (by omega) c⟩

theorem cap_pair (hn : n+2 ≤ A.D+1) (c : Bool)
    (h : ∀ s, p s → q (A.push c (A.push c s))) : A.cap n p ≤ A.cap (n+2) q := by
  exact A.cap_map (fun s => A.push c (A.push c s)) h
    fun _ _ hc => A.clash_push (A.clash_push hc (by omega) c) (by omega) c

theorem cap_double (hn : n+2 ≤ A.D+1)
    (h : ∀ c s, p s → q (A.push c (A.push c s))) : 2 * A.cap n p ≤ A.cap (n+2) q := by
  let z (c : Bool) (s : S) := q s ∧ A.front c s
  have each (c : Bool) : A.cap n p ≤ A.cap (n+2) (z c) :=
    A.cap_pair hn c fun s hs => ⟨h c s hs, A.pair c s⟩
  rw [two_mul]
  exact (Nat.add_le_add (each false) (each true)).trans
    (A.cap_add (fun _ hs => hs.1) (fun _ hs => hs.1)
      fun _ _ hs ht => ⟨0, by omega, false, hs.2, ht.2⟩)

theorem cap_any (n : ℕ) (hn : 1 ≤ n) : A.P false n + A.P true n ≤ A.cap n A.forced := by
  exact A.cap_add (p := A.front false) (q := A.front true)
    (fun _ h => ⟨_, h⟩) (fun _ h => ⟨_, h⟩)
    fun _ _ hs ht => ⟨0, by omega, false, hs, ht⟩

theorem P_base (c : Bool) (n : ℕ) (hn : 1 ≤ n) (hd : n ≤ A.D+1) :
    2^((n-1)/2) ≤ A.P c n := by
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases small : n ≤ 2
    · rw [show (n-1)/2 = 0 by omega, pow_zero]
      obtain ⟨s, hs⟩ := A.constant c
      exact A.cap_one ⟨s, hs 0 (Nat.zero_le _)⟩
    obtain ⟨l, rfl⟩ : ∃ l, n = l+2 := ⟨n-2, by omega⟩
    have sum := (Nat.add_le_add (ih l (by omega) false (by omega) (by omega))
      (ih l (by omega) true (by omega) (by omega))).trans (A.cap_any l (by omega))
    rw [show (l+2-1)/2 = (l-1)/2+1 by omega, pow_succ, mul_two]
    exact sum.trans (A.cap_pair hd c fun s _ => A.pair c s)


def feed (c : Bool) : ℕ → S → S
  | 0, s => s
  | k+1, s => A.push c (feed c k s)

omit [Fintype S] in
theorem feed_clash {s t : S} (k : ℕ) (h : A.clash n s t) (hd : n+k ≤ A.D+1) (c : Bool) :
    A.clash (n+k) (A.feed c k s) (A.feed c k t) := by
  induction k with
  | zero => exact h
  | succ k ih => exact A.clash_push (ih (by omega)) (by omega) c

omit [Fintype S] in
theorem feed_run {s : S} (k : ℕ) (h : A.front b s) (hd : k ≤ A.D) :
    A.run (A.feed b k s) b 0 (k+1) := by
  induction k with
  | zero =>
    intro j _ hj
    have : j = 0 := by omega
    subst j
    exact h
  | succ k ih =>
    have prev := ih (by omega)
    rintro (_|j) _ hj
    · exact A.same (prev 0 le_rfl (by omega))
    exact A.shift (prev j (by omega) (by omega)) (by omega) b

theorem switch_bound {k : ℕ} (hk : A.Maximal b k) (hlt : k < A.D) :
    A.P (!b) (A.D-k) ≤ size (A.gap b) := by
  let f (s : S) := A.push b (A.feed (!b) k s)
  apply (A.cap_map (l := A.D+1) (q := A.gap b) f ?_ ?_).trans (A.cap_size _ _)
  · intro s hs
    have prev := A.feed_run k hs (by omega)
    have old : A.run (f s) (!b) 1 (k+1) := by
      rintro (_|i) hi he
      · omega
      exact A.shift (prev i (by omega) (by omega)) (by omega) b
    refine ⟨?_, old 1 le_rfl (by omega)⟩
    intro c hc
    by_cases e : c = b
    · subst c
      exact hk.no hlt ⟨f s, hc, old⟩
    have eq : c = !b := by cases c <;> cases b <;> simp_all
    rw [eq] at hc
    apply hk.no hlt
    refine ⟨A.push b (f s), A.pair b _, ?_⟩
    rintro (_|i) hi he
    · omega
    apply A.shift _ (by omega)
    by_cases hi0 : i = 0
    · simpa [hi0] using hc
    exact old i (by omega) (by omega)
  · intro s t hc
    have shifted := A.feed_clash k hc (by omega) (!b)
    rw [show A.D-k+k = A.D by omega] at shifted
    exact A.clash_push shifted le_rfl b

omit [Fintype S] in
theorem turn_succ {r : ℕ} (h : A.turn b r) (hp : 0 < r) (hd : r < A.D) :
    A.turn b (r+1) := by
  obtain ⟨s, hs, ht⟩ := h
  refine ⟨A.push b s, ?_, A.shift ht hd b⟩
  rintro (_|i) _ hi
  · exact A.same (hs 0 le_rfl (by omega))
  exact A.shift (hs i (by omega) (by omega)) (by omega) b

end System
end
end TaskMemManuscript.Pair
