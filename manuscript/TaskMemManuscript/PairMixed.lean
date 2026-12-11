import TaskMemManuscript.PairShort

/-!
The mixed case counts suffixes `b(!b)^t` in odd/even pairs, with a constant
suffix and a final `b` suffix. When the maximal run stops before the horizon,
the switch class supplies the remaining states. At the horizon the two longest
suffixes supply them instead. For the opposite run of length two, the proof
also counts the incompatible suffixes `bbb`, `(!b)(!b)b`, and
`(!b)(!b)(!b)b*`. The one-step maximum uses the odd-length projection bound.
-/

namespace TaskMemManuscript.Pair.System

open Finset
noncomputable section

variable {S : Type} [Fintype S] (A : System S) {b : Bool}

private def mixedBlock (n t : ℕ) (s : S) : Prop :=
  A.F s (n - (t+1)) b ∧
    (∀ i, n-t ≤ i → i < n → A.F s i (!b)) ∧
    (t % 2 = 1 → A.F s (n-(t+2)) b)

private def mixedBlocks (n h : ℕ) (s : S) : Prop :=
  ∃ t, 1 ≤ t ∧ t ≤ 2*h ∧ mixedBlock A (b := b) n t s

omit [Fintype S] in
private theorem mixed_block_shift {n t : ℕ} (hn : n+2 ≤ A.D+1)
    (ht : t+1 ≤ n) (ho : t % 2 = 1 → t+2 ≤ n)
    (c : Bool) (s : S) (hs : mixedBlock A (b := b) n t s) :
    mixedBlock A (b := b) (n+2) t (A.push c (A.push c s)) := by
  rcases hs with ⟨h₁, h₂, h₃⟩
  constructor
  · have h := A.pair_shift h₁ (by omega : n-(t+1)+2 ≤ A.D) c
    convert h using 1
    omega
  constructor
  · intro i hi hj
    have hii : 2 ≤ i := by omega
    have h := A.pair_shift (h₂ (i-2) (by omega) (by omega)) (by omega : (i-2)+2 ≤ A.D) c
    convert h using 1
    omega
  · intro he
    have hn' := ho he
    have h := A.pair_shift (h₃ he) (by omega : n-(t+2)+2 ≤ A.D) c
    convert h using 1
    omega

private theorem mixed_block_grow {n t : ℕ} (q : ℕ)
    (hn : n+2*q ≤ A.D+1) (ht : t+1 ≤ n)
    (ho : t % 2 = 1 → t+2 ≤ n) :
    2^q * A.cap n (mixedBlock A (b := b) n t) ≤
      A.cap (n+2*q) (mixedBlock A (b := b) (n+2*q) t) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hn' : n+2*q+2 ≤ A.D+1 := by omega
      have ih' := ih (by omega)
      have step := A.cap_double (p := mixedBlock A (b := b) (n+2*q) t)
        (q := mixedBlock A (b := b) (n+2*q+2) t) hn' (fun c s hs =>
        A.mixed_block_shift (b := b) (n := n+2*q) (t := t) hn'
          (by omega) (by intro; omega) c s hs)
      have hm : 2 * (2^q * A.cap n (mixedBlock A (b := b) n t)) ≤
          2 * A.cap (n+2*q) (mixedBlock A (b := b) (n+2*q) t) := by omega
      have hp : 2^(q+1) = 2 * 2^q := by simp [pow_succ, Nat.mul_comm]
      rw [hp]
      have hidx : n+2*(q+1) = n+2*q+2 := by omega
      rw [hidx]
      simpa [Nat.mul_assoc] using (le_trans hm step)

omit [Fintype S] in
private theorem mixed_seed_short {k t : ℕ} (hk : A.Maximal b k) (ht : t ≤ k) :
    A.seed b t := by
  rcases hk.yes with ⟨s, hs, hr⟩
  exact ⟨s, hs, fun j h₁ h₂ => hr j h₁ (by omega)⟩

private theorem mixed_block_even {k j : ℕ} (hk : A.Maximal b k)
    (hj : 2*j+2 ≤ k) :
    1 ≤ A.cap (2*j+3) (mixedBlock A (b := b) (2*j+3) (2*j+2)) := by
  obtain ⟨s, hs, hr⟩ := A.mixed_seed_short hk hj
  apply A.cap_one
  refine ⟨s, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa [front] using hs
  · intro i h₁ h₂
    apply hr i <;> omega
  · intro h
    omega

private theorem mixed_block_odd {k j : ℕ} (hk : A.Maximal b k)
    (hj : 2*j+2 ≤ k) :
    1 ≤ A.cap (2*j+3) (mixedBlock A (b := b) (2*j+3) (2*j+1)) := by
  obtain ⟨s, hs, hr⟩ := A.mixed_seed_short hk (show 2*j+1 ≤ k by omega)
  have hjd : 2*j+2 ≤ A.D := le_trans hj hk.le
  apply A.cap_one
  refine ⟨A.push b s, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · have h := A.shift hs (by omega) b
    convert h using 1
    omega
  · intro i h₁ h₂
    have hi : 2 ≤ i := by omega
    have h := A.shift (hr (i-1) (by omega) (by omega)) (by omega) b
    convert h using 1
    omega
  · intro _
    have h := A.same hs
    convert h using 1
    omega

private theorem mixed_block_count {m k j : ℕ} (hd : 2*m ≤ A.D)
    (hk : A.Maximal b k) (hj : 2*j+2 ≤ k) (hjm : j+1 ≤ m) :
    2^(m-j-1) ≤ A.cap (2*m+1) (mixedBlock A (b := b) (2*m+1) (2*j+1)) ∧
    2^(m-j-1) ≤ A.cap (2*m+1) (mixedBlock A (b := b) (2*m+1) (2*j+2)) := by
  have hq : 2*j+3+2*(m-j-1) = 2*m+1 := by omega
  have hg₁ := A.mixed_block_grow (b := b) (t := 2*j+1) (n := 2*j+3)
    (m-j-1) (by omega) (by omega) (by intro; omega)
  have hg₂ := A.mixed_block_grow (b := b) (t := 2*j+2) (n := 2*j+3)
    (m-j-1) (by omega) (by omega) (by intro h; omega)
  rw [hq] at hg₁ hg₂
  have hs₁ := A.mixed_block_odd hk hj
  have hs₂ := A.mixed_block_even hk hj
  constructor <;> nlinarith

omit [Fintype S] in
private theorem mixed_block_clash {n t u : ℕ} (htu : t < u) (hu : u < n)
    {s z : S} (hs : mixedBlock A (b := b) n t s)
    (hz : mixedBlock A (b := b) n u z) : A.clash n s z := by
  refine ⟨n-(t+1), by omega, b, hs.1, ?_⟩
  apply hz.2.1 <;> omega

private theorem mixed_blocks_count {m k h : ℕ} (hd : 2*m ≤ A.D)
    (hk : A.Maximal b k) (hh : 2*h ≤ k) (hm : h ≤ m) :
    2^m + 2^m ≤ A.cap (2*m+1) (mixedBlocks A (b := b) (2*m+1) h) +
      2^(m-h) + 2^(m-h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hh' : 2*h ≤ k := by omega
    have hm' : h ≤ m := by omega
    have hnext : h+1 ≤ m := by omega
    have hi := ih hh' hm'
    have hc := A.mixed_block_count (b := b) hd hk (j := h) (by omega) hnext
    let n := 2*m+1
    let odd := mixedBlock A (b := b) n (2*h+1)
    let even := mixedBlock A (b := b) n (2*h+2)
    let prev := mixedBlocks A (b := b) n h
    let more : S → Prop := fun s => prev s ∨ odd s
    have h₁ : A.cap n prev + A.cap n odd ≤ A.cap n more := by
      apply A.cap_add
      · intro s hs; exact Or.inl hs
      · intro s hs; exact Or.inr hs
      · intro s z hs hz
        obtain ⟨t, ht₁, ht₂, ht⟩ := hs
        exact A.mixed_block_clash (by omega) (by dsimp [n]; omega) ht hz
    have h₂ : A.cap n more + A.cap n even ≤
        A.cap n (mixedBlocks A (b := b) n (h+1)) := by
      apply A.cap_add
      · intro s hs
        rcases hs with hs | hs
        · obtain ⟨t, ht₁, ht₂, ht⟩ := hs
          exact ⟨t, ht₁, by omega, ht⟩
        · exact ⟨2*h+1, by omega, by omega, hs⟩
      · intro s hs
        exact ⟨2*h+2, by omega, by omega, hs⟩
      · intro s z hs hz
        rcases hs with hs | hs
        · obtain ⟨t, ht₁, ht₂, ht⟩ := hs
          exact A.mixed_block_clash (by omega) (by dsimp [n]; omega) ht hz
        · exact A.mixed_block_clash (by omega) (by dsimp [n]; omega) hs hz
    have hp : 2^(m-h) = 2 * 2^(m-(h+1)) := by
      have he : m-h = (m-(h+1))+1 := by omega
      rw [he, pow_succ]
      omega
    change 2^m + 2^m ≤ A.cap n (mixedBlocks A (b := b) n (h+1)) +
      2^(m-(h+1)) + 2^(m-(h+1))
    obtain ⟨hc₁, hc₂⟩ := hc
    have he : m-h-1 = m-(h+1) := by omega
    rw [he] at hc₁ hc₂
    dsimp [n, prev, odd, even] at hi hc₁ hc₂ h₁ h₂ ⊢
    rw [hp] at hi
    omega

private def mixedEnd (n l : ℕ) (c : Bool) (s : S) : Prop :=
  ∀ i, n-l ≤ i → i < n → A.F s i c

omit [Fintype S] in
private theorem mixed_end_shift {n l : ℕ} {d : Bool} (hn : n+2 ≤ A.D+1)
    (hl : l ≤ n) (c : Bool) (s : S) (hs : mixedEnd A n l d s) :
    mixedEnd A (n+2) l d (A.push c (A.push c s)) := by
  intro i h₁ h₂
  have hi : 2 ≤ i := by omega
  have h := A.pair_shift (hs (i-2) (by omega) (by omega)) (by omega : (i-2)+2 ≤ A.D) c
  convert h using 1
  omega

private theorem mixed_end_count {m h : ℕ} (hd : 2*m ≤ A.D) (hh : h ≤ m)
    (c : Bool) : 2^(m-h) ≤ A.cap (2*m+1) (mixedEnd A (2*m+1) (2*h+1) c) := by
  have hp : ∀ q, 2*h+1+2*q ≤ A.D+1 →
      2^q ≤ A.cap (2*h+1+2*q) (mixedEnd A (2*h+1+2*q) (2*h+1) c) := by
    intro q
    induction q with
    | zero =>
      intro hq
      simp only [Nat.mul_zero, Nat.add_zero, pow_zero]
      obtain ⟨s, hs⟩ := A.constant c
      apply A.cap_one
      exact ⟨s, fun i _ hi => hs i (by omega)⟩
    | succ q ih =>
      intro hq
      have hn : 2*h+1+2*q+2 ≤ A.D+1 := by omega
      have ih' := ih (by omega)
      have step := A.cap_double
        (p := mixedEnd A (2*h+1+2*q) (2*h+1) c)
        (q := mixedEnd A (2*h+1+2*q+2) (2*h+1) c) hn
        (fun d s hs => A.mixed_end_shift hn (by omega) d s hs)
      have he : 2*h+1+2*(q+1) = 2*h+1+2*q+2 := by omega
      rw [he, pow_succ]
      nlinarith
  have hn : 2*h+1+2*(m-h) = 2*m+1 := by omega
  have hc := hp (m-h) (by omega)
  rwa [hn] at hc

private theorem mixed_cap_front {n : ℕ} {p q : S → Prop}
    (hn : n+2 ≤ A.D+1) (c : Bool)
    (h : ∀ s, p s → q (A.push c (A.push c s))) :
    A.cap n p ≤ A.cap (n+2) (fun s => A.front c s ∧ q s) := by
  apply A.cap_pair hn c
  intro s hs
  exact ⟨A.pair c s, h s hs⟩

private theorem mixed_blocks_front {m h : ℕ} (hd : 2*m ≤ A.D) (hm : h+1 ≤ m) :
    A.cap (2*(m-1)+1) (mixedBlocks A (b := b) (2*(m-1)+1) h) ≤
      A.cap (2*m+1) (fun s => A.front b s ∧ mixedBlocks A (b := b) (2*m+1) h s) := by
  have hn : 2*(m-1)+1+2 = 2*m+1 := by omega
  have hs := A.mixed_cap_front (n := 2*(m-1)+1) (by omega) b
    (p := mixedBlocks A (b := b) (2*(m-1)+1) h)
    (q := mixedBlocks A (b := b) (2*(m-1)+1+2) h)
    (by
      intro s hs
      obtain ⟨t, ht₁, ht₂, ht⟩ := hs
      refine ⟨t, ht₁, ht₂, ?_⟩
      apply A.mixed_block_shift (by omega) (by omega) ?_ b s ht
      intro ho
      omega)
  rwa [hn] at hs

private theorem mixed_end_front {m h : ℕ} (hd : 2*m ≤ A.D) (hm : h+1 ≤ m)
    (c : Bool) :
    2^(m-1-h) ≤ A.cap (2*m+1)
      (fun s => A.front b s ∧ mixedEnd A (2*m+1) (2*h+1) c s) := by
  have hcount := A.mixed_end_count (m := m-1) (h := h) (by omega) (by omega) c
  have hn : 2*(m-1)+1+2 = 2*m+1 := by omega
  have hs := A.mixed_cap_front (n := 2*(m-1)+1) (by omega) b
    (p := mixedEnd A (2*(m-1)+1) (2*h+1) c)
    (q := mixedEnd A (2*(m-1)+1+2) (2*h+1) c)
    (fun s hs => A.mixed_end_shift (by omega) (by omega) b s hs)
  rw [hn] at hs
  omega

omit [Fintype S] in
private theorem mixed_blocks_end_clash {n h : ℕ} (hn : 2*h+1 ≤ n)
    {s z : S} (hs : mixedBlocks A (b := b) n h s)
    (hz : mixedEnd A n (2*h+1) (!b) z) : A.clash n s z := by
  obtain ⟨t, ht₁, ht₂, ht⟩ := hs
  refine ⟨n-(t+1), by omega, b, ht.1, ?_⟩
  apply hz <;> omega

omit [Fintype S] in
private theorem mixed_blocks_last_clash {n h : ℕ} (hn : 2*h+1 ≤ n)
    {s z : S} (hs : mixedBlocks A (b := b) n h s)
    (hz : mixedEnd A n 1 b z) : A.clash n s z := by
  obtain ⟨t, ht₁, ht₂, ht⟩ := hs
  refine ⟨n-1, by omega, !b, ?_, ?_⟩
  · apply ht.2.1 <;> omega
  · simpa using hz (n-1) (by omega) (by omega)

omit [Fintype S] in
private theorem mixed_ends_clash {n l : ℕ} (hl : 1 ≤ l) (hn : l ≤ n)
    {s z : S} (hs : mixedEnd A n l (!b) s) (hz : mixedEnd A n 1 b z) :
    A.clash n s z := by
  refine ⟨n-1, by omega, !b, hs (n-1) (by omega) (by omega), ?_⟩
  simpa using hz (n-1) (by omega) (by omega)

private theorem mixed_front_three {n h : ℕ} (hn : 2*h+1 ≤ n) :
    A.cap n (fun s => A.front b s ∧ mixedBlocks A (b := b) n h s) +
      A.cap n (fun s => A.front b s ∧ mixedEnd A n (2*h+1) (!b) s) +
      A.cap n (fun s => A.front b s ∧ mixedEnd A n 1 b s) ≤ A.cap n (A.front b) := by
  let p : S → Prop := fun s => A.front b s ∧ mixedBlocks A (b := b) n h s
  let q : S → Prop := fun s => A.front b s ∧ mixedEnd A n (2*h+1) (!b) s
  let r : S → Prop := fun s => A.front b s ∧ mixedEnd A n 1 b s
  let pq : S → Prop := fun s => p s ∨ q s
  have h₁ : A.cap n p + A.cap n q ≤ A.cap n pq := by
    apply A.cap_add
    · intro s hs; exact Or.inl hs
    · intro s hs; exact Or.inr hs
    · intro s z hs hz
      exact A.mixed_blocks_end_clash hn hs.2 hz.2
  have h₂ : A.cap n pq + A.cap n r ≤ A.cap n (A.front b) := by
    apply A.cap_add
    · intro s hs; rcases hs with hs | hs <;> exact hs.1
    · intro s hs; exact hs.1
    · intro s z hs hz
      rcases hs with hs | hs
      · exact A.mixed_blocks_last_clash hn hs.2 hz.2
      · exact A.mixed_ends_clash (by omega) (by omega) hs.2 hz.2
  exact le_trans (Nat.add_le_add_right h₁ _) h₂

private theorem mixed_switch_count {m k h : ℕ} (hd : A.D = 2*m)
    (hk : A.Maximal b k) (hh : h = k/2) (hm : h < m) :
    2^(m-1-h) ≤ size (A.gap b) := by
  have hklt : k < A.D := by omega
  have hp := A.P_base (!b) (A.D-k) (by omega) (by omega)
  have hs := A.switch_bound hk hklt
  have he : (A.D-k-1)/2 = m-1-h := by omega
  rw [he] at hp
  omega

private theorem mixed_front_final {m k : ℕ} (hd : A.D = 2*m)
    (hm : 1 ≤ m) (hk : A.Maximal b k) (hfull : k = 2*m) :
    2^(m-1) + 2^(m-1) ≤ A.cap (2*m+1)
      (fun s => A.front b s ∧ mixedBlocks A (b := b) (2*m+1) m s) := by
  let n := 2*m+1
  let j := m-1
  let p : S → Prop := fun s => A.front b s ∧ mixedBlocks A (b := b) n j s
  let q := mixedBlock A (b := b) n (2*j+1)
  let r := mixedBlock A (b := b) n (2*j+2)
  let pq : S → Prop := fun s => p s ∨ q s
  have hprev := A.mixed_blocks_count (m := m-1) (h := m-1)
    (by omega) hk (by omega) (by omega)
  have hfront := A.mixed_blocks_front (b := b) (m := m) (h := m-1)
    (by omega) (by omega)
  have hpair := A.mixed_block_count (m := m) (j := m-1)
    (by omega) hk (by omega) (by omega)
  have h₁ : A.cap n p + A.cap n q ≤ A.cap n pq := by
    apply A.cap_add
    · intro s hs; exact Or.inl hs
    · intro s hs; exact Or.inr hs
    · intro s z hs hz
      obtain ⟨t, ht₁, ht₂, ht⟩ := hs.2
      exact A.mixed_block_clash (by dsimp [j]; omega) (by dsimp [n, j]; omega) ht hz
  have h₂ : A.cap n pq + A.cap n r ≤ A.cap n
      (fun s => A.front b s ∧ mixedBlocks A (b := b) n m s) := by
    apply A.cap_add
    · intro s hs
      rcases hs with hs | hs
      · exact ⟨hs.1, by
          obtain ⟨t, ht₁, ht₂, ht⟩ := hs.2
          exact ⟨t, ht₁, by dsimp [j] at *; omega, ht⟩⟩
      · have hf := hs.2.2 (by omega : (2*j+1)%2 = 1)
        have he : n-(2*j+1+2) = 0 := by dsimp [n, j]; omega
        rw [he] at hf
        exact ⟨hf, ⟨2*j+1, by omega, by dsimp [j]; omega, hs⟩⟩
    · intro s hs
      have hf := hs.1
      have he : n-(2*j+2+1) = 0 := by dsimp [n, j]; omega
      rw [he] at hf
      exact ⟨hf, ⟨2*j+2, by omega, by dsimp [j]; omega, hs⟩⟩
    · intro s z hs hz
      rcases hs with hs | hs
      · obtain ⟨t, ht₁, ht₂, ht⟩ := hs.2
        exact A.mixed_block_clash (by dsimp [j]; omega) (by dsimp [n, j]; omega) ht hz
      · exact A.mixed_block_clash (by omega) (by dsimp [n, j]; omega) hs hz
  obtain ⟨hodd, heven⟩ := hpair
  have he : m-(m-1)-1 = 0 := by omega
  rw [he] at hodd heven
  simp only [pow_zero] at hodd heven
  have ht : (m-1)-(m-1) = 0 := Nat.sub_self _
  rw [ht] at hprev
  simp only [pow_zero] at hprev
  dsimp [n, j, p, q, r] at h₁ h₂
  omega

theorem mixed_side {m k : ℕ} (hd : A.D = 2*m) (hm : 2 ≤ m)
    (hk : A.Maximal b k) :
    3*2^m ≤ 2*size (A.side b) + 2 := by
  let h := k/2
  have hh : 2*h ≤ k := by dsimp [h]; omega
  have hhm : h ≤ m := by have := hk.le; dsimp [h]; omega
  have hpow : 2^m = 2 * 2^(m-1) := by
    have he : m = (m-1)+1 := by omega
    conv_lhs => rw [he]
    simp [pow_succ, Nat.mul_comm]
  have hside := A.add_front_gap b
  have hsize := A.cap_size (2*m+1) (A.front b)
  by_cases hsmall : h < m
  · have hblocks := A.mixed_blocks_count (m := m-1) (h := h)
      (by omega) hk hh (by omega)
    have hfront := A.mixed_blocks_front (b := b) (m := m) (h := h)
      (by omega) (by omega)
    have hconstant := A.mixed_end_front (b := b) (m := m) (h := h)
      (by omega) (by omega) (!b)
    have hlast := A.mixed_end_front (b := b) (m := m) (h := 0)
      (by omega) (by omega) b
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_add] at hlast
    have htotal := A.mixed_front_three (b := b) (n := 2*m+1) (h := h) (by omega)
    have hgap := A.mixed_switch_count (m := m) (h := h) hd hk rfl hsmall
    rw [hpow]
    omega
  · have he : h = m := by omega
    have hfull : k = 2*m := by have := hk.le; dsimp [h] at he; omega
    have hf := A.mixed_front_final hd (by omega) hk hfull
    have hlast := A.mixed_end_front (b := b) (m := m) (h := 0)
      (by omega) (by omega) b
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_add] at hlast
    have htotal := A.mixed_front_three (b := b) (n := 2*m+1) (h := m) (by omega)
    rw [hpow]
    omega

private def mixedAt (n i : ℕ) (c : Bool) (s : S) : Prop := A.F s (n-(i+1)) c

private def mixedExtra (n i : ℕ) (s : S) : Prop :=
  match i with
  | 0 => mixedAt A n 2 b s ∧ mixedAt A n 1 b s ∧ mixedAt A n 0 b s
  | 1 => mixedAt A n 2 (!b) s ∧ mixedAt A n 1 (!b) s ∧ mixedAt A n 0 b s
  | _ => mixedAt A n 4 (!b) s ∧ mixedAt A n 3 (!b) s ∧
      mixedAt A n 2 (!b) s ∧ mixedAt A n 1 b s

omit [Fintype S] in
private theorem mixed_at_shift {n i : ℕ} {d : Bool} (hn : n+2 ≤ A.D+1)
    (hi : i < n) (c : Bool) {s : S} (hs : mixedAt A n i d s) :
    mixedAt A (n+2) i d (A.push c (A.push c s)) := by
  have h := A.pair_shift hs (by omega : n-(i+1)+2 ≤ A.D) c
  have he : n+2-(i+1) = n-(i+1)+2 := by omega
  change A.F (A.push c (A.push c s)) (n+2-(i+1)) d
  rw [he]
  exact h

omit [Fintype S] in
private theorem mixed_extra_shift {n i : ℕ} (hn : n+2 ≤ A.D+1)
    (hi : i < 3) (hv : if i=2 then 5 ≤ n else 3 ≤ n)
    (c : Bool) {s : S} (hs : mixedExtra A (b := b) n i s) :
    mixedExtra A (b := b) (n+2) i (A.push c (A.push c s)) := by
  interval_cases i
  · rcases hs with ⟨h₁, h₂, h₃⟩
    exact ⟨A.mixed_at_shift hn (by simp at hv; omega) c h₁,
      A.mixed_at_shift hn (by simp at hv; omega) c h₂,
      A.mixed_at_shift hn (by simp at hv; omega) c h₃⟩
  · rcases hs with ⟨h₁, h₂, h₃⟩
    exact ⟨A.mixed_at_shift hn (by simp at hv; omega) c h₁,
      A.mixed_at_shift hn (by simp at hv; omega) c h₂,
      A.mixed_at_shift hn (by simp at hv; omega) c h₃⟩
  · rcases hs with ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨A.mixed_at_shift hn (by simp at hv; omega) c h₁,
      A.mixed_at_shift hn (by simp at hv; omega) c h₂,
      A.mixed_at_shift hn (by simp at hv; omega) c h₃,
      A.mixed_at_shift hn (by simp at hv; omega) c h₄⟩

private theorem mixed_extra_grow {n i : ℕ} (q : ℕ) (hn : n+2*q ≤ A.D+1)
    (hi : i < 3) (hv : if i=2 then 5 ≤ n else 3 ≤ n) :
    2^q * A.cap n (fun s => A.forced s ∧ mixedExtra A (b := b) n i s) ≤
      A.cap (n+2*q) (fun s => A.forced s ∧ mixedExtra A (b := b) (n+2*q) i s) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hn' : n+2*q+2 ≤ A.D+1 := by omega
    have hv' : if i=2 then 5 ≤ n+2*q else 3 ≤ n+2*q := by
      by_cases hi₂ : i=2 <;> simp [hi₂] at hv ⊢ <;> omega
    have step := A.cap_double
      (p := fun s => A.forced s ∧ mixedExtra A (b := b) (n+2*q) i s)
      (q := fun s => A.forced s ∧ mixedExtra A (b := b) (n+2*q+2) i s) hn'
      (fun c s hs => ⟨⟨c, A.pair c s⟩, A.mixed_extra_shift hn' hi hv' c hs.2⟩)
    have ih' := ih (by omega)
    have hidx : n+2*(q+1) = n+2*q+2 := by omega
    rw [hidx, pow_succ]
    nlinarith

private theorem mixed_extra_base {m : ℕ} (hd : A.D = 2*m) (hm : 2 ≤ m)
    (ht : A.turn (!b) 2) :
    1 ≤ A.cap 3 (fun s => A.forced s ∧ mixedExtra A (b := b) 3 0 s) ∧
    1 ≤ A.cap 3 (fun s => A.forced s ∧ mixedExtra A (b := b) 3 1 s) ∧
    1 ≤ A.cap 5 (fun s => A.forced s ∧ mixedExtra A (b := b) 5 2 s) := by
  obtain ⟨s₀, hc⟩ := A.constant b
  have ht3 := A.turn_succ ht (by omega) (by omega)
  obtain ⟨s₁, ha, hb⟩ := ht
  obtain ⟨s₂, ha3, hb3⟩ := ht3
  have h₀ : 1 ≤ A.cap 3 (fun s => A.forced s ∧ mixedExtra A (b := b) 3 0 s) := by
    apply A.cap_one
    exact ⟨s₀, ⟨⟨b, hc 0 (by omega)⟩, hc 0 (by omega), hc 1 (by omega), hc 2 (by omega)⟩⟩
  have h₁ : 1 ≤ A.cap 3 (fun s => A.forced s ∧ mixedExtra A (b := b) 3 1 s) := by
    apply A.cap_one
    refine ⟨s₁, ⟨⟨!b, ha 0 (by omega) (by omega)⟩, ?_, ?_, ?_⟩⟩
    · exact ha 0 (by omega) (by omega)
    · exact ha 1 (by omega) (by omega)
    · simpa [mixedAt] using hb
  have h₂ : 1 ≤ A.cap 5 (fun s => A.forced s ∧ mixedExtra A (b := b) 5 2 s) := by
    apply A.cap_one
    refine ⟨s₂, ⟨⟨!b, ha3 0 (by omega) (by omega)⟩, ?_, ?_, ?_, ?_⟩⟩
    · exact ha3 0 (by omega) (by omega)
    · exact ha3 1 (by omega) (by omega)
    · exact ha3 2 (by omega) (by omega)
    · simpa [mixedAt] using hb3
  exact ⟨h₀, h₁, h₂⟩

private theorem mixed_extra_count {m : ℕ} (hd : A.D = 2*m) (hm : 2 ≤ m)
    (ht : A.turn (!b) 2) :
    2^(m-1) ≤ A.cap (2*m+1) (fun s => A.forced s ∧ mixedExtra A (b := b) (2*m+1) 0 s) ∧
    2^(m-1) ≤ A.cap (2*m+1) (fun s => A.forced s ∧ mixedExtra A (b := b) (2*m+1) 1 s) ∧
    2^(m-2) ≤ A.cap (2*m+1) (fun s => A.forced s ∧ mixedExtra A (b := b) (2*m+1) 2 s) := by
  obtain ⟨h₀, h₁, h₂⟩ := A.mixed_extra_base hd hm ht
  have hg₀ := A.mixed_extra_grow (b := b) (n := 3) (i := 0) (m-1) (by omega) (by omega) (by simp)
  have hg₁ := A.mixed_extra_grow (b := b) (n := 3) (i := 1) (m-1) (by omega) (by omega) (by simp)
  have hg₂ := A.mixed_extra_grow (b := b) (n := 5) (i := 2) (m-2) (by omega) (by omega) (by simp)
  have he₁ : 3+2*(m-1) = 2*m+1 := by omega
  have he₂ : 5+2*(m-2) = 2*m+1 := by omega
  rw [he₁] at hg₀ hg₁
  rw [he₂] at hg₂
  constructor
  · exact le_trans (by simpa using Nat.mul_le_mul_left (2^(m-1)) h₀) hg₀
  constructor
  · exact le_trans (by simpa using Nat.mul_le_mul_left (2^(m-1)) h₁) hg₁
  · exact le_trans (by simpa using Nat.mul_le_mul_left (2^(m-2)) h₂) hg₂

private theorem mixed_blocks_forced {m h : ℕ} (hd : 2*m ≤ A.D) (hm : h+1 ≤ m) :
    2*A.cap (2*(m-1)+1) (mixedBlocks A (b := b) (2*(m-1)+1) h) ≤
      A.cap (2*m+1) (fun s => A.forced s ∧ mixedBlocks A (b := b) (2*m+1) h s) := by
  let n := 2*(m-1)+1
  have hn : n+2 = 2*m+1 := by dsimp [n]; omega
  have hs := A.cap_double (n := n) (by dsimp [n]; omega)
    (p := mixedBlocks A (b := b) n h)
    (q := fun s => A.forced s ∧ mixedBlocks A (b := b) (n+2) h s)
    (by
      intro c s hs
      refine ⟨⟨c, A.pair c s⟩, ?_⟩
      obtain ⟨t, ht₁, ht₂, ht⟩ := hs
      refine ⟨t, ht₁, ht₂, ?_⟩
      apply A.mixed_block_shift (by dsimp [n]; omega) (by dsimp [n]; omega) ?_ c s ht
      intro ho
      dsimp [n] at *
      omega)
  rw [hn] at hs
  exact hs

private theorem mixed_end_forced {m h : ℕ} (hd : 2*m ≤ A.D) (hm : h+1 ≤ m) :
    2^(m-h) ≤ A.cap (2*m+1)
      (fun s => A.forced s ∧ mixedEnd A (2*m+1) (2*h+1) (!b) s) := by
  let n := 2*(m-1)+1
  have hcount := A.mixed_end_count (m := m-1) (h := h) (by omega) (by omega) (!b)
  have hn : n+2 = 2*m+1 := by dsimp [n]; omega
  have hs := A.cap_double (n := n) (by dsimp [n]; omega)
    (p := mixedEnd A n (2*h+1) (!b))
    (q := fun s => A.forced s ∧ mixedEnd A (n+2) (2*h+1) (!b) s)
    (fun c s hs => ⟨⟨c, A.pair c s⟩, A.mixed_end_shift (by dsimp [n]; omega)
      (by dsimp [n]; omega) c s hs⟩)
  rw [hn] at hs
  have he : m-h = (m-1-h)+1 := by omega
  rw [he, pow_succ]
  dsimp [n] at hs
  nlinarith

private theorem mixed_full_blocks_forced {m k : ℕ} (hd : A.D = 2*m)
    (hm : 1 ≤ m) (hk : A.Maximal b k) (hfull : k = 2*m) :
    2*2^m ≤ A.cap (2*m+1)
      (fun s => A.forced s ∧ mixedBlocks A (b := b) (2*m+1) m s) + 2 := by
  let n := 2*m+1
  let j := m-1
  let p : S → Prop := fun s => A.forced s ∧ mixedBlocks A (b := b) n j s
  let q := mixedBlock A (b := b) n (2*j+1)
  let r := mixedBlock A (b := b) n (2*j+2)
  let pq : S → Prop := fun s => p s ∨ q s
  have hprev := A.mixed_blocks_count (m := m-1) (h := m-1)
    (by omega) hk (by omega) (by omega)
  have hfront := A.mixed_blocks_forced (b := b) (m := m) (h := m-1)
    (by omega) (by omega)
  have hpair := A.mixed_block_count (m := m) (j := m-1)
    (by omega) hk (by omega) (by omega)
  have h₁ : A.cap n p + A.cap n q ≤ A.cap n pq := by
    apply A.cap_add
    · intro s hs; exact Or.inl hs
    · intro s hs; exact Or.inr hs
    · intro s z hs hz
      obtain ⟨t, ht₁, ht₂, ht⟩ := hs.2
      exact A.mixed_block_clash (by dsimp [j]; omega) (by dsimp [n, j]; omega) ht hz
  have h₂ : A.cap n pq + A.cap n r ≤ A.cap n
      (fun s => A.forced s ∧ mixedBlocks A (b := b) n m s) := by
    apply A.cap_add
    · intro s hs
      rcases hs with hs | hs
      · exact ⟨hs.1, by
          obtain ⟨t, ht₁, ht₂, ht⟩ := hs.2
          exact ⟨t, ht₁, by dsimp [j] at *; omega, ht⟩⟩
      · have hf := hs.2.2 (by omega : (2*j+1)%2 = 1)
        have he : n-(2*j+1+2) = 0 := by dsimp [n, j]; omega
        rw [he] at hf
        exact ⟨⟨b, hf⟩, ⟨2*j+1, by omega, by dsimp [j]; omega, hs⟩⟩
    · intro s hs
      have hf := hs.1
      have he : n-(2*j+2+1) = 0 := by dsimp [n, j]; omega
      rw [he] at hf
      exact ⟨⟨b, hf⟩, ⟨2*j+2, by omega, by dsimp [j]; omega, hs⟩⟩
    · intro s z hs hz
      rcases hs with hs | hs
      · obtain ⟨t, ht₁, ht₂, ht⟩ := hs.2
        exact A.mixed_block_clash (by dsimp [j]; omega) (by dsimp [n, j]; omega) ht hz
      · exact A.mixed_block_clash (by omega) (by dsimp [n, j]; omega) hs hz
  obtain ⟨hodd, heven⟩ := hpair
  have he : m-(m-1)-1 = 0 := by omega
  rw [he] at hodd heven
  simp only [pow_zero] at hodd heven
  have ht : (m-1)-(m-1) = 0 := Nat.sub_self _
  rw [ht] at hprev
  simp only [pow_zero] at hprev
  have hp : 2^m = 2 * 2^(m-1) := by
    have he : m = (m-1)+1 := by omega
    conv_lhs => rw [he]
    simp [pow_succ, Nat.mul_comm]
  rw [hp]
  dsimp [n, j, p, q, r] at h₁ h₂
  omega

omit [Fintype S] in
private theorem mixed_extra_clash {n i j : ℕ} (hn : 5 ≤ n) (hij : i < j) (hj : j < 3)
    {s z : S} (hs : mixedExtra A (b := b) n i s)
    (hz : mixedExtra A (b := b) n j z) : A.clash n s z := by
  have hi : i < 3 := by omega
  interval_cases i <;> interval_cases j
  · exact ⟨n-3, by omega, b, hs.1, hz.1⟩
  · exact ⟨n-3, by omega, b, hs.1, hz.2.2.1⟩
  · refine ⟨n-2, by omega, !b, hs.2.1, ?_⟩
    simpa [mixedAt] using hz.2.2.2

omit [Fintype S] in
private theorem mixed_tail_extra_clash {n h i : ℕ} (hn : 5 ≤ n) (hh : 1 ≤ h)
    (hlen : 2*h+1 ≤ n) (hi : i < 3) {s z : S}
    (hs : mixedBlocks A (b := b) n h s ∨ mixedEnd A n (2*h+1) (!b) s)
    (hz : mixedExtra A (b := b) n i z) : A.clash n s z := by
  have hlast (hz' : mixedAt A n 0 b z) : A.clash n s z := by
    have hzEnd : mixedEnd A n 1 b z := by
      intro j h₁ h₂
      have he : j = n-1 := by omega
      subst j
      exact hz'
    rcases hs with hs | hs
    · exact A.mixed_blocks_last_clash hlen hs hzEnd
    · exact A.mixed_ends_clash (by omega) hlen hs hzEnd
  interval_cases i
  · exact hlast hz.2.2
  · exact hlast hz.2.2
  · rcases hs with hs | hs
    · obtain ⟨t, ht₁, ht₂, ht⟩ := hs
      by_cases ht1 : t = 1
      · subst t
        refine ⟨n-3, by omega, b, ?_, ?_⟩
        · simpa using ht.2.2 (by decide)
        · exact hz.2.2.1
      · refine ⟨n-2, by omega, !b, ?_, ?_⟩
        · apply ht.2.1 <;> omega
        · simpa [mixedAt] using hz.2.2.2
    · refine ⟨n-2, by omega, !b, ?_, ?_⟩
      · apply hs <;> omega
      · simpa [mixedAt] using hz.2.2.2

private theorem mixed_forced_pack {n h : ℕ} (hn : 5 ≤ n) (hh : 1 ≤ h)
    (hlen : 2*h+1 ≤ n) :
    A.cap n (fun s => A.forced s ∧ mixedBlocks A (b := b) n h s) +
    A.cap n (fun s => A.forced s ∧ mixedEnd A n (2*h+1) (!b) s) +
    A.cap n (fun s => A.forced s ∧ mixedExtra A (b := b) n 0 s) +
    A.cap n (fun s => A.forced s ∧ mixedExtra A (b := b) n 1 s) +
    A.cap n (fun s => A.forced s ∧ mixedExtra A (b := b) n 2 s) ≤ A.cap n A.forced := by
  let p : S → Prop := fun s => A.forced s ∧ mixedBlocks A (b := b) n h s
  let q : S → Prop := fun s => A.forced s ∧ mixedEnd A n (2*h+1) (!b) s
  let x (i : ℕ) : S → Prop := fun s => A.forced s ∧ mixedExtra A (b := b) n i s
  let pq : S → Prop := fun s => p s ∨ q s
  let pq0 : S → Prop := fun s => pq s ∨ x 0 s
  let pq01 : S → Prop := fun s => pq0 s ∨ x 1 s
  have h₁ : A.cap n p + A.cap n q ≤ A.cap n pq := by
    apply A.cap_add
    · intro s hs; exact Or.inl hs
    · intro s hs; exact Or.inr hs
    · intro s z hs hz
      exact A.mixed_blocks_end_clash hlen hs.2 hz.2
  have h₂ : A.cap n pq + A.cap n (x 0) ≤ A.cap n pq0 := by
    apply A.cap_add
    · intro s hs; exact Or.inl hs
    · intro s hs; exact Or.inr hs
    · intro s z hs hz
      apply A.mixed_tail_extra_clash hn hh hlen (by omega) ?_ hz.2
      rcases hs with hs | hs
      · exact Or.inl hs.2
      · exact Or.inr hs.2
  have h₃ : A.cap n pq0 + A.cap n (x 1) ≤ A.cap n pq01 := by
    apply A.cap_add
    · intro s hs; exact Or.inl hs
    · intro s hs; exact Or.inr hs
    · intro s z hs hz
      rcases hs with hs | hs
      · apply A.mixed_tail_extra_clash hn hh hlen (by omega) ?_ hz.2
        rcases hs with hs | hs
        · exact Or.inl hs.2
        · exact Or.inr hs.2
      · exact A.mixed_extra_clash hn (by omega) (by omega) hs.2 hz.2
  have h₄ : A.cap n pq01 + A.cap n (x 2) ≤ A.cap n A.forced := by
    apply A.cap_add
    · intro s hs
      rcases hs with (hs | hs) | hs
      · rcases hs with hs | hs <;> exact hs.1
      · exact hs.1
      · exact hs.1
    · intro s hs; exact hs.1
    · intro s z hs hz
      rcases hs with (hs | hs) | hs
      · apply A.mixed_tail_extra_clash hn hh hlen (by omega) ?_ hz.2
        rcases hs with hs | hs
        · exact Or.inl hs.2
        · exact Or.inr hs.2
      · exact A.mixed_extra_clash hn (by omega) (by omega) hs.2 hz.2
      · exact A.mixed_extra_clash hn (by omega) (by omega) hs.2 hz.2
  dsimp [p, q, x] at h₁ h₂ h₃ h₄
  omega

private theorem mixed_card : size A.forced + size (A.gap b) + size (A.gap (!b)) ≤ Fintype.card S := by
  classical
  let p : S → Prop := fun s => A.forced s ∨ A.gap b s
  have h₁ : size A.forced + size (A.gap b) ≤ size p := by
    apply size_add
    · intro s hs; exact Or.inl hs
    · intro s hs; exact Or.inr hs
    · intro s hf hg
      obtain ⟨c, hc⟩ := hf
      exact hg.1 c hc
  have h₂ : size p + size (A.gap (!b)) ≤ size (fun _ : S => True) := by
    apply size_add
    · intros; trivial
    · intros; trivial
    · intro s hp hg
      rcases hp with hf | hb
      · obtain ⟨c, hc⟩ := hf
        exact hg.1 c hc
      · have hu := A.unique hb.2 hg.2
        cases b <;> simp at hu
  have he : size (fun _ : S => True) = Fintype.card S := by simp [size]
  rw [he] at h₂
  omega

private theorem mixed_constant_final {m : ℕ} (hd : A.D = 2*m) :
    1 ≤ A.cap (2*m+1)
      (fun s => A.forced s ∧ mixedEnd A (2*m+1) (2*m+1) (!b) s) := by
  obtain ⟨s, hs⟩ := A.constant (!b)
  apply A.cap_one
  refine ⟨s, ⟨⟨!b, hs 0 (by omega)⟩, ?_⟩⟩
  intro i hi hj
  exact hs i (by omega)

theorem mixed_two {m k : ℕ} (hd : A.D = 2*m) (hm : 2 ≤ m)
    (hk : A.Maximal b k) (pk : 0 < k) (ht : A.turn (!b) 2)
    (hg : 2^m ≤ size (A.gap (!b))) : 4*2^m ≤ Fintype.card S + 2 := by
  have hp : 2^m = 2*2^(m-1) := by
    have he : m = (m-1)+1 := by omega
    conv_lhs => rw [he]
    simp [pow_succ, Nat.mul_comm]
  have hp2 : 2^(m-1) = 2*2^(m-2) := by
    have he : m-1 = (m-2)+1 := by omega
    conv_lhs => rw [he]
    simp [pow_succ, Nat.mul_comm]
  have hcard := A.mixed_card (b := b)
  have hsize := A.cap_size (2*m+1) A.forced
  by_cases hk1 : k = 1
  · have ht1 := A.immediate hk pk
    have hproj₀ := A.odd_b (m := m+1) ht1 (by omega) (by omega) b
    have hproj₁ := A.odd_b (m := m+1) ht1 (by omega) (by omega) (!b)
    have he : 2*(m+1)-1 = 2*m+1 := by omega
    rw [he, pow_succ] at hproj₀ hproj₁
    have hany := A.cap_any (2*m+1) (by omega)
    have hgap := A.mixed_switch_count (m := m) (h := 0) hd hk (by omega) (by omega)
    simp only [Nat.sub_zero] at hgap
    rw [hp] at hproj₀ hproj₁ hg ⊢
    cases b <;> simp_all only [Bool.not_true, Bool.not_false] <;> omega
  · let h := k/2
    have hh : 2*h ≤ k := by dsimp [h]; omega
    have hhpos : 1 ≤ h := by dsimp [h]; omega
    have hhm : h ≤ m := by have := hk.le; dsimp [h]; omega
    have hpack := A.mixed_forced_pack (b := b) (n := 2*m+1) (h := h)
      (by omega) hhpos (by omega)
    obtain ⟨he₀, he₁, he₂⟩ := A.mixed_extra_count hd hm ht
    by_cases hsmall : h < m
    · have hblocks := A.mixed_blocks_count (m := m-1) (h := h)
        (by omega) hk hh (by omega)
      have hforced := A.mixed_blocks_forced (b := b) (m := m) (h := h)
        (by omega) (by omega)
      have hconstant := A.mixed_end_forced (b := b) (m := m) (h := h)
        (by omega) (by omega)
      have hgap := A.mixed_switch_count (m := m) (h := h) hd hk rfl hsmall
      have hpow : 2^(m-h) = 2*2^(m-1-h) := by
        have he : m-h = (m-1-h)+1 := by omega
        rw [he, pow_succ]
        omega
      have hbound : 2^(m-h) ≤ 2^(m-1) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [hpow] at hconstant hbound
      rw [hp] at hg ⊢
      omega
    · have he : h = m := by omega
      have hfull : k = 2*m := by have := hk.le; dsimp [h] at he; omega
      have hforced := A.mixed_full_blocks_forced hd (by omega) hk hfull
      have hconstant := A.mixed_constant_final (b := b) hd
      rw [he] at hpack
      have hfour : 4 ≤ 2^m := by
        have hfour := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hm
        norm_num at hfour
        exact hfour
      rw [hp] at hforced hg ⊢
      omega

end
end TaskMemManuscript.Pair.System
