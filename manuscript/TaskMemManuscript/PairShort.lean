import TaskMemManuscript.PairGaps

/-! Short forced prefixes in the asymmetric case. Each extra pair of
positions propagates both first-bit counts into either new first bit. -/

namespace TaskMemManuscript.Pair.System
noncomputable section
variable {S : Type} [Fintype S] (A : System S) {b : Bool} {m r : ℕ}

/-- The new seed ba is incompatible with every extension beginning bb. -/
private theorem grow (ht : A.turn b 1) (n : ℕ) (hn : 1 ≤ n) (hd : n ≤ A.D) :
    A.P b n + 1 ≤ A.P b (n+1) := by
  let left := fun s => A.front b s ∧ A.F s 1 b
  let right := fun s => A.front b s ∧ A.F s 1 (!b)
  have hp : A.P b n ≤ A.cap (n+1) left :=
    A.cap_map (A.push b) (fun _ h => ⟨A.same h, A.shift h (by omega) b⟩)
      fun _ _ h => A.clash_push h hd b
  obtain ⟨s, hs, hg⟩ := ht
  have hq : 1 ≤ A.cap (n+1) right := A.cap_one ⟨s, hs 0 le_rfl (by decide), hg⟩
  exact (Nat.add_le_add hp hq).trans (A.cap_add (fun _ h => h.1) (fun _ h => h.1)
    fun _ _ h g => ⟨1, by omega, b, h.2, g.2⟩)

private theorem small_b (ht : A.turn b 1) (hd : 3 ≤ A.D) :
    2 ≤ A.P b 2 ∧ 3 ≤ A.P b 3 ∧ 4 ≤ A.P b 4 := by
  have h := A.P_base b 1 le_rfl (by omega)
  have h₂ := A.grow ht 1 (by decide) (by omega)
  have h₃ := A.grow ht 2 (by decide) (by omega)
  have h₄ := A.grow ht 3 (by decide) (by omega)
  norm_num at *
  omega

private theorem small_a (ht : A.turn b 1) (hd : 3 ≤ A.D) (hu : A.turn (!b) 3) :
    4 ≤ A.P (!b) 4 := by
  let a := !b
  let block := fun (c : Bool) s => A.front a s ∧ A.F s 2 c
  have first : 2 ≤ A.cap 4 (block b) := by
    apply (A.small_b ht hd).1.trans
    apply A.cap_pair (by omega) a
    exact fun s h => ⟨A.pair a s, A.shift (A.shift h (by omega) a) (by omega) a⟩
  let last := fun c s => block a s ∧ A.F s 3 c
  have second : 1 ≤ A.cap 4 (last a) := by
    obtain ⟨s, hs⟩ := A.constant a
    exact A.cap_one ⟨s, ⟨hs 0 (by omega), hs 2 (by omega)⟩, hs 3 hd⟩
  have third : 1 ≤ A.cap 4 (last (!a)) := by
    obtain ⟨s, hs, he⟩ := hu
    exact A.cap_one ⟨s, ⟨hs 0 le_rfl (by decide), hs 2 (by decide) (by decide)⟩, he⟩
  have rest : 2 ≤ A.cap 4 (block a) :=
    (Nat.add_le_add second third).trans (A.cap_add (fun _ h => h.1) (fun _ h => h.1)
      fun _ _ h g => ⟨3, by decide, a, h.2, g.2⟩)
  exact (Nat.add_le_add first rest).trans (A.cap_add (fun _ h => h.1) (fun _ h => h.1)
    fun _ _ h g => ⟨2, by decide, b, h.2, g.2⟩)

/-- At an early change, either first bit allows four suffixes of length four. -/
theorem early (ht : A.turn b 1) (hu : A.turn (!b) 3) (c : Bool)
    (hm : 2 ≤ m) (hd : 2*m ≤ A.D) : 2^m ≤ A.P c (2*m) := by
  induction m, hm using Nat.le_induction generalizing c with
  | base =>
    by_cases e : c = b
    · subst c
      exact (A.small_b ht (by omega)).2.2
    · have : c = !b := by cases c <;> cases b <;> simp_all
      rw [this]
      exact A.small_a ht (by omega) hu
  | succ m hm ih =>
    rw [pow_succ, mul_two, Nat.mul_succ]
    exact (Nat.add_le_add (ih b (by omega)) (ih (!b) (by omega))).trans
      (A.next_P _ (by omega) (by omega) c b)

private theorem boost (c : Bool) (n w t : ℕ) (hn : 1 ≤ n)
    (hd : n+2*t+2 ≤ A.D+1) (h : w ≤ A.P b n + A.P (!b) n) :
    w * 2^t ≤ A.P c (n+2*t+2) := by
  induction t generalizing c with
  | zero =>
    rw [pow_zero, mul_one]
    exact h.trans (A.next_P n hn hd c b)
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, mul_two, Nat.mul_succ, ← add_assoc]
    have prev (d : Bool) := ih d (by omega)
    exact (Nat.add_le_add (prev b) (prev (!b))).trans
      (A.next_P _ (by omega) (by omega) c b)

private theorem even_b (ht : A.turn b 1) (hm : 2 ≤ m) (hd : 2*m ≤ A.D) :
    7*2^m ≤ 8*A.P b (2*m) ∧ 6*2^m ≤ 8*A.P (!b) (2*m) := by
  obtain ⟨h₂, _, h₄⟩ := A.small_b ht (by omega)
  have base := A.P_base (!b) 2 (by decide) (by omega)
  have add := A.next_P 2 (by omega) (by omega) (!b) b
  norm_num at base add
  by_cases e : m = 2
  · subst m
    norm_num
    omega
  obtain ⟨t, rfl⟩ : ∃ t, m = t+3 := ⟨m-3, by omega⟩
  have bound (c : Bool) : 7 * 2^t ≤ A.P c (4+2*t+2) :=
    A.boost (b := b) c 4 7 t (by omega) (by omega) (by omega)
  have u := bound b
  have v := bound (!b)
  rw [pow_add, show 2*(t+3) = 4+2*t+2 by omega]
  norm_num
  omega

theorem odd_b (ht : A.turn b 1) (hm : 3 ≤ m) (hd : 2*m ≤ A.D+2) (c : Bool) :
    5*2^m ≤ 8*A.P c (2*m-1) := by
  have h₃ := (A.small_b ht (by omega)).2.1
  have base := A.P_base (!b) 3 (by decide) (by omega)
  norm_num at base
  obtain ⟨t, rfl⟩ : ∃ t, m = t+3 := ⟨m-3, by omega⟩
  have bound : 5 * 2^t ≤ A.P c (3+2*t+2) :=
    A.boost (b := b) c 3 5 t (by omega) (by omega) (by omega)
  rw [pow_add, show 2*(t+3)-1 = 3+2*t+2 by omega]
  norm_num
  omega

/-- In the asymmetric case the direction without an immediate turn must
pay for its missing suffixes with states carrying a dash. -/
theorem late_side (hd : A.D = 2*m) (hm : 2 ≤ m) (ht : A.turn b 1)
    (hr : A.First (!b) r) (hl : 3 ≤ r) :
    5*2^m ≤ 2*size (A.side (!b)) + 2 := by
  have gap := A.first_gap hr (by omega)
  have step := A.block_step hr (j := 1) le_rfl (by omega)
  rw [hd, Bool.not_not] at gap
  rw [hd, Bool.not_not, A.block_one, show 1+1 = (2:ℕ) by rfl] at step
  have side := A.add_front_gap (!b)
  by_cases r3 : r = 3
  · subst r
    have hu := hr.yes (by omega)
    have first := A.early ht hu b hm hd.ge
    have last := A.early ht hu (!b) hm hd.ge
    have bound := A.block_last (!b) 1 (by omega)
    rw [show A.D-1+1 = 2*m by omega, show 1+1 = (2:ℕ) by rfl] at bound
    have base := A.P_base b (2*m-1) (by omega) (by omega)
    rw [show (2*m-1-1)/2 = m-1 by omega] at base
    have e : 2^m = 2^(m-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    omega
  have next := A.block_step hr (j := 2) (by omega) (by omega)
  rw [hd, Bool.not_not, show 2+1 = (3:ℕ) by rfl] at next
  by_cases small : m = 2
  · subst m
    have u := A.small_b ht (by omega)
    have bound := A.block_last (!b) 2 (by omega)
    have base := A.P_base (!b) 3 (by omega) (by omega)
    rw [hd] at bound
    norm_num at bound base step next gap ⊢
    omega
  have first := (A.even_b ht hm hd.ge).1
  have second := A.odd_b ht (by omega : 3 ≤ m) (by omega) b
  have third := A.even_b ht (by omega : 2 ≤ m-1) (by omega)
  rw [show 2*(m-1) = 2*m-2 by omega] at third
  have e : 2^m = 2^(m-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  suffices rest : 9*2^m ≤ 16*A.block (!b) 3 by omega
  by_cases r4 : r = 4
  · have base := A.odd_b ht (by omega : 3 ≤ m) (by omega) (!b)
    have bound := A.block_last (!b) 2 (by omega)
    rw [show A.D-2+1 = 2*m-1 by omega, show 2+1 = (3:ℕ) by rfl] at bound
    omega
  by_cases r5 : r = 5
  · have more := A.block_step hr (j := 3) (by omega) (by omega)
    have bound := A.block_last (!b) 3 (by omega)
    rw [show A.D-3+1 = 2*m-2 by omega] at bound
    have base := A.P_base b (A.D-3) (by omega) (by omega)
    rw [show (A.D-3-1)/2 = m-2 by omega] at base
    have two : 2^m = 2^(m-2)*4 := by
      rw [show (4:ℕ) = 2^2 by rfl, ← pow_add, Nat.sub_add_cancel hm]
    rw [Bool.not_not] at more
    omega
  have tail := A.block_tail hr 3 (by omega) (by omega)
  rw [show (A.D-3)/2 = m-2 by omega, show (A.D-3+1)/2 = m-1 by omega] at tail
  have two : 2^m = 2^(m-2)*4 := by
    rw [show (4:ℕ) = 2^2 by rfl, ← pow_add, Nat.sub_add_cancel hm]
  have three : 2^m = 2^(m-3)*8 := by
    rw [show (8:ℕ) = 2^3 by rfl, ← pow_add, Nat.sub_add_cancel (by omega : 3 ≤ m)]
  have le : 2^((A.D+1-r)/2) ≤ (2:ℕ)^(m-3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

end
end TaskMemManuscript.Pair.System
