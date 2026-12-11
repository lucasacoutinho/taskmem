import TaskMemManuscript.PairPacking

namespace TaskMemManuscript.Pair.System
open Finset
noncomputable section
variable {S : Type} [Fintype S] (A : System S)

/-! Counting the disjoint classes preceding the first forced change of bit. -/

variable {b : Bool} {m r : ℕ}

theorem side_sum (b : Bool) : size (A.side b) + size (A.side (!b)) ≤ Fintype.card S := by
  have h : size (A.side b) + size (A.side (!b)) ≤ size (fun _ : S => True) := by
    apply size_add (fun _ _ => trivial) (fun _ _ => trivial)
    rintro s (h | h) (g | g)
    · have := A.unique h g
      cases b <;> contradiction
    · exact g.1 _ h
    · exact h.1 _ g
    · have := A.unique h.2 g.2
      cases b <;> contradiction
  simpa [size] using h

theorem add_front_gap (b : Bool) :
    size (A.front b) + size (A.gap b) ≤ size (A.side b) :=
  size_add (fun _ h => Or.inl h) (fun _ h => Or.inr h) fun _ h g => g.1 _ h

theorem first_gap (hr : A.First b r) (hd : 0 < A.D) :
    A.P (!b) A.D ≤ size (A.gap b) := by
  have hk : A.Maximal b 0 := by
    obtain ⟨s, hs⟩ := A.constant b
    refine ⟨Nat.zero_le _, ⟨s, hs 0 (by omega), fun _ _ _ => by omega⟩, ?_⟩
    rintro _ ⟨u, h, g⟩
    apply hr.no 1 le_rfl hr.lo
    refine ⟨u, ?_, g 1 le_rfl (by omega)⟩
    intro i _ hi
    simpa [front, show i = 0 by omega] using h
  exact A.switch_bound hk hd

/-- A run of j times b followed by a true gap, then the old opposite letter. -/
def hole (b : Bool) (j : ℕ) (s : S) := A.run s b 0 j ∧ ∀ c, ¬ A.F s j c
def block (b : Bool) (j : ℕ) := size (fun s => A.run s b 0 j)

theorem block_one (b : Bool) : A.block b 1 = size (A.front b) := by
  have h : (fun s => A.run s b 0 1) = A.front b := by
    funext s
    apply propext
    constructor
    · exact fun e => e 0 le_rfl (by omega)
    · intro e j _ hj
      simpa [front, show j = 0 by omega] using e
  rw [block, h]

omit [Fintype S] in
private theorem hole_image {j : ℕ} (hr : A.First b r) (hj : 1 ≤ j) (hj' : j+2 ≤ r)
    (s : S) (h : A.front (!b) s) : A.hole b j (A.feed b (j+1) s) := by
  have hd := hr.hi
  have left : A.run (A.feed b (j+1) s) b 0 j := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i+1 := ⟨j-1, by omega⟩
    have eq : ∀ k, A.feed b (k+2) s = A.feed b k (A.push b (A.push b s)) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (A.push b) ih
    rw [show i+1+1 = i+2 by omega, eq]
    exact A.feed_run i (A.pair b s) (by omega)
  have shifted (k : ℕ) (hk : k ≤ A.D) : A.F (A.feed b k s) k (!b) := by
    induction k with
    | zero => exact h
    | succ k ih => exact A.shift (ih (by omega)) (by omega) b
  refine ⟨left, ?_⟩
  intro c hc
  by_cases e : c = b
  · subst c
    apply hr.no (j+1) (by omega) (by omega)
    refine ⟨_, ?_, shifted (j+1) (by omega)⟩
    intro l hl hl'
    by_cases he : l = j
    · simpa [he] using hc
    exact left l hl (by omega)
  · have eq : c = !b := by cases c <;> cases b <;> simp_all
    exact hr.no j hj (by omega) ⟨_, left, eq ▸ hc⟩

theorem block_step {j : ℕ} (hr : A.First b r) (hj : 1 ≤ j) (hj' : j+2 ≤ r) :
    A.P (!b) (A.D-j) + A.block b (j+1) ≤ A.block b j := by
  have hd := hr.hi
  have bound : A.P (!b) (A.D-j) ≤ size (A.hole b j) :=
    (A.cap_map (l := A.D-j+(j+1)) (A.feed b (j+1)) (A.hole_image hr hj hj')
      fun _ _ h => A.feed_clash (j+1) h (by omega) b).trans (A.cap_size _ _)
  apply (Nat.add_le_add bound (le_refl (A.block b (j+1)))).trans
  unfold block
  exact size_add (fun _ h => h.1) (fun _ h i hi hi' => h i hi (by omega))
    fun _ h g => h.2 _ (g j (by omega) (by omega))

theorem block_last (b : Bool) (j : ℕ) (hj : j ≤ A.D) :
    A.P b (A.D-j+1) ≤ A.block b (j+1) := by
  unfold block
  apply (A.cap_map (p := A.front b) (q := fun s => A.run s b 0 (j+1)) (n := A.D-j+1) (l := A.D-j+1+j) (A.feed b j) (fun _ h => A.feed_run j h hj)
    fun _ _ h => A.feed_clash j h (by omega) b).trans
  exact A.cap_size _ _

/-- The remaining baseline telescopes by pairs of consecutive powers. -/
theorem block_tail (hr : A.First b r) (j : ℕ) (lo : 1 ≤ j) (hi : j+1 ≤ r) :
    2^((A.D-j)/2) + 2^((A.D-j+1)/2) ≤ A.block b j + 2^((A.D+1-r)/2) := by
  have hd := hr.hi
  by_cases endrun : r = j+1
  · have h := A.block_last b (j-1) (by omega)
    rw [show j-1+1 = j by omega] at h
    have bound := (A.P_base b _ (by omega : 1 ≤ A.D-(j-1)+1) (by omega)).trans h
    rw [show (A.D-(j-1)+1-1)/2 = (A.D-j+1)/2 by omega] at bound
    rw [show A.D+1-r = A.D-j by omega]
    omega
  have step := A.block_step hr lo (by omega)
  have tail := block_tail hr (j+1) (by omega) (by omega)
  have base := A.P_base (!b) (A.D-j) (by omega) (by omega)
  rw [show A.D-j-1 = A.D-(j+1) by omega] at base
  rw [show A.D-(j+1)+1 = A.D-j by omega] at tail
  rw [show (A.D-j+1)/2 = (A.D-(j+1))/2+1 by omega, pow_succ]
  omega
termination_by r-j

theorem next_P (n : ℕ) (hn : 1 ≤ n) (hd : n+2 ≤ A.D+1) (c b : Bool) :
    A.P b n + A.P (!b) n ≤ A.P c (n+2) := by
  have sum : A.P b n + A.P (!b) n ≤ A.cap n A.forced := by
    cases b
    · exact A.cap_any n hn
    · rw [Nat.add_comm]
      exact A.cap_any n hn
  exact sum.trans (A.cap_pair hd c fun s _ => A.pair c s)

theorem gap_total (hd : A.D = 2*m) (hm : 2 ≤ m) (hr : A.First b r) :
    ∃ c, A.P (!b) (2*m) + A.P c (2*m-1) + 2^m ≤ size (A.side b) + 2^(m-r/2) := by
  have hgap := A.first_gap hr (by omega)
  rw [hd] at hgap
  have both := A.add_front_gap b
  have hmin := hr.lo
  by_cases short : r = 2
  · subst r
    refine ⟨b, ?_⟩
    have a := A.next_P (2*m-1) (by omega) (by omega) b b
    have f := A.cap_size (2*m-1+2) (A.front b)
    change A.P b _ ≤ _ at f
    have base := A.P_base (!b) (2*m-1) (by omega) (by omega)
    rw [show (2*m-1-1)/2 = m-1 by omega] at base
    have e : 2^m = 2^(m-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
    norm_num
    omega
  refine ⟨!b, ?_⟩
  have step := A.block_step hr (j := 1) le_rfl (by omega)
  rw [hd, A.block_one, show 1+1 = (2:ℕ) by rfl] at step
  have rest := A.block_tail hr 2 (by omega) (by omega)
  rw [hd, show (2*m-2)/2 = m-1 by omega, show (2*m-2+1)/2 = m-1 by omega,
    show (2*m+1-r)/2 = m-r/2 by omega] at rest
  have e : 2^m = 2^(m-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  omega

end
end TaskMemManuscript.Pair.System
