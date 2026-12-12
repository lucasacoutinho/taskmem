import TaskMemManuscript.PairPacking

namespace TaskMemManuscript.Pair.System

noncomputable section

variable {S : Type} (A : System S)

private theorem cap_pairs [Fintype S] (P : ℕ → S → Prop) (n l : ℕ)
    (hn : n + 2*l ≤ A.D+1)
    (hp : ∀ a, a < l → ∀ c s, P a s → P (a+1) (A.push c (A.push c s))) :
    2^l * A.cap n (P 0) ≤ A.cap (n+2*l) (P l) := by
  induction l with
  | zero => simp
  | succ l ih =>
      have hn' : n + 2*l ≤ A.D+1 := by omega
      have hp' : ∀ a, a < l → ∀ c s, P a s → P (a+1) (A.push c (A.push c s)) := by
        intros a ha
        exact hp a (by omega)
      have h₁ := ih hn' hp'
      have h₂ := A.cap_double (n := n+2*l) (p := P l) (q := P (l+1)) (by omega)
        (hp l (by omega))
      have h₃ : 2 * (2^l * A.cap n (P 0)) ≤ 2 * A.cap (n+2*l) (P l) :=
        Nat.mul_le_mul_left 2 h₁
      have hn'' : n + 2*(l+1) = n + 2*l + 2 := by omega
      rw [hn'']
      calc
        2^(l+1) * A.cap n (P 0) = 2 * (2^l * A.cap n (P 0)) := by
          rw [pow_succ]
          ring
        _ ≤ 2 * A.cap (n+2*l) (P l) := h₃
        _ ≤ A.cap (n+2*l+2) (P (l+1)) := h₂

private def repeatFront (s : S) : S := by
  classical
  exact A.push (if h : A.forced s then Classical.choose h else false) s

private theorem repeatFront_first {s : S} (h : A.forced s) (hd : 0 < A.D) :
    ∃ b, A.F (A.repeatFront s) 0 b ∧ A.F (A.repeatFront s) 1 b := by
  classical
  let b := Classical.choose h
  have hb : A.F s 0 b := Classical.choose_spec h
  refine ⟨b, ?_, ?_⟩
  · simpa [repeatFront, h, b, front] using A.same hb
  · have hs := A.shift hb hd b
    simpa [repeatFront, h, b] using hs

private theorem repeatFront_shift {s : S} {i : ℕ} {b : Bool}
    (h : A.F s i b) (hi : i < A.D) :
    A.F (A.repeatFront s) (i+1) b := by
  classical
  unfold repeatFront
  exact A.shift h hi _

private theorem cap_repeat [Fintype S] {n : ℕ} {p q : S → Prop} (hn : n ≤ A.D)
    (hp : ∀ s, p s → q (A.repeatFront s)) :
    A.cap n p ≤ A.cap (n+1) q := by
  apply A.cap_map A.repeatFront hp
  intro s t h
  obtain ⟨i, hi, b, hs, ht⟩ := h
  refine ⟨i+1, by omega, b, ?_, ?_⟩
  · exact A.repeatFront_shift hs (by omega)
  · exact A.repeatFront_shift ht (by omega)

private def tailAt (b : Bool) (t x : ℕ) (s : S) : Prop :=
  A.F s x b ∧ ∀ i, 1 ≤ i → i ≤ t → A.F s (x+i) (!b)

private theorem seed_tail {b : Bool} {t : ℕ} (h : A.seed b t) :
    ∃ s, A.front b s ∧ A.tailAt b t 0 s := by
  obtain ⟨s, hb, ht⟩ := h
  refine ⟨s, hb, hb, ?_⟩
  intro i hi hj
  simpa using ht i (by omega) (by omega)

private theorem tail_shift {b c : Bool} {t x : ℕ} {s : S}
    (h : A.tailAt b t x s) (hd : x+t < A.D) :
    A.tailAt b t (x+1) (A.push c s) := by
  obtain ⟨h0, hr⟩ := h
  constructor
  · simpa using A.shift h0 (by omega) c
  · intro i hi hj
    have h' := A.shift (hr i hi hj) (by omega) c
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

private theorem tail_pair_shift {b c : Bool} {t x : ℕ} {s : S}
    (h : A.tailAt b t x s) (hd : x+t+2 ≤ A.D) :
    A.tailAt b t (x+2) (A.push c (A.push c s)) := by
  obtain ⟨h0, hr⟩ := h
  constructor
  · simpa using A.pair_shift h0 (by omega) c
  · intro i hi hj
    have h' := A.pair_shift (hr i hi hj) (by omega) c
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h'

private theorem tail_packed [Fintype S] {b : Bool} {t L : ℕ} (hs : A.seed b t)
    (hd : t+L ≤ A.D) :
    2^(L/2) ≤ A.cap (t+1+L) (fun s => A.forced s ∧ A.tailAt b t L s) := by
  obtain ⟨s, hfront, htail⟩ := A.seed_tail hs
  let r := L % 2
  let q := L / 2
  have hr : r ≤ 1 := by dsimp [r]; omega
  have hL : L = r + 2*q := by dsimp [r, q]; omega
  have hbase : ∃ u, A.forced u ∧ A.tailAt b t r u := by
    rcases Nat.eq_zero_or_pos r with hz | hp
    · rw [hz]
      exact ⟨s, ⟨b, hfront⟩, htail⟩
    · have he : r = 1 := by omega
      rw [he]
      refine ⟨A.push b s, ⟨b, A.same hfront⟩, ?_⟩
      exact A.tail_shift htail (by omega)
  let P : ℕ → S → Prop := fun a s => A.forced s ∧ A.tailAt b t (r+2*a) s
  have h1 : 1 ≤ A.cap (t+1+r) (P 0) := by
    apply A.cap_one
    simpa [P] using hbase
  have hp : ∀ a, a < q → ∀ c u, P a u → P (a+1) (A.push c (A.push c u)) := by
    intro a ha c u hu
    constructor
    · exact ⟨c, A.pair c u⟩
    · have ht := A.tail_pair_shift hu.2 (c := c) (by omega)
      simpa [P, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add] using ht
  have h2 := A.cap_pairs P (t+1+r) q (by omega) hp
  have h3 : 2^q * 1 ≤ 2^q * A.cap (t+1+r) (P 0) := Nat.mul_le_mul_left _ h1
  have h4 := le_trans h3 h2
  simpa [P, ← hL, q, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h4

private def equalAt (i : ℕ) (s : S) : Prop := ∃ b, A.F s i b ∧ A.F s (i+1) b

private theorem equal_pair_shift {i : ℕ} {s : S} {c : Bool}
    (h : A.equalAt i s) (hd : i+3 ≤ A.D) :
    A.equalAt (i+2) (A.push c (A.push c s)) := by
  obtain ⟨b, h1, h2⟩ := h
  refine ⟨b, A.pair_shift h1 (by omega) c, ?_⟩
  have h := A.pair_shift h2 (by omega) c
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem repeat_tail {b : Bool} {t x : ℕ} {s : S}
    (h : A.tailAt b t x s) (hd : x+t < A.D) :
    A.tailAt b t (x+1) (A.repeatFront s) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · simpa using A.repeatFront_shift h1 (by omega)
  · intro i hi hj
    have h := A.repeatFront_shift (h2 i hi hj) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

/-!
An odd switch has an extra suffix with an unrestricted last position. Its only
possible overlap with the opposite full suffixes is the one-switch family. For
that family, require two positions at the start of the odd suffix to be equal.
The odd suffix forces opposite bits there. Starting from the one-switch seed,
we prepend pairs, repeat the current front bit once, and prepend the remaining
pairs. The repeat supplies the equality without reducing the number of choices.
-/
private theorem tail1_guarded [Fintype S] {b : Bool} {L h : ℕ}
    (hs : A.seed b 1) (hd : L+1 ≤ A.D)
    (hL : L % 2 = 1) (hh : h % 2 = 0) (hbound : h+1 ≤ L) :
    2^(L/2) ≤ A.cap (2+L)
      (fun s => A.forced s ∧ A.tailAt b 1 L s ∧ A.equalAt h s) := by
  let l := h/2
  let r := (L-h-1)/2
  have heq : h = 2*l := by dsimp [l]; omega
  have htot : L = 2*l+2*r+1 := by dsimp [l, r]; omega
  have hr := A.tail_packed (L := 2*r) hs (by omega)
  have hr' : 2^r ≤ A.cap (2+2*r)
      (fun s => A.forced s ∧ A.tailAt b 1 (2*r) s) := by
    simpa using hr
  let Q : S → Prop := fun s => A.forced s ∧ A.tailAt b 1 (2*r+1) s ∧ A.equalAt 0 s
  have hrepeat : A.cap (2+2*r) (fun s => A.forced s ∧ A.tailAt b 1 (2*r) s) ≤
      A.cap (3+2*r) Q := by
    have hn : 3+2*r = (2+2*r)+1 := by omega
    rw [hn]
    apply A.cap_repeat (by omega)
    intro s hs'
    have he := A.repeatFront_first hs'.1 (by omega)
    refine ⟨⟨he.choose, he.choose_spec.1⟩, A.repeat_tail hs'.2 (by omega), ?_⟩
    simpa [equalAt] using he
  let P : ℕ → S → Prop := fun a s =>
    A.forced s ∧ A.tailAt b 1 (2*r+1+2*a) s ∧ A.equalAt (2*a) s
  have hp : ∀ a, a < l → ∀ c s, P a s → P (a+1) (A.push c (A.push c s)) := by
    intro a ha c s hs'
    refine ⟨⟨c, A.pair c s⟩, ?_, ?_⟩
    · have ht := A.tail_pair_shift hs'.2.1 (c := c) (by omega)
      simpa [P, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add] using ht
    · have he := A.equal_pair_shift hs'.2.2 (c := c) (by omega)
      simpa [P, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add] using he
  have hbase : 2^r ≤ A.cap (3+2*r) (P 0) := by
    apply le_trans hr' ?_
    simpa [P, Q] using hrepeat
  have hpairs := A.cap_pairs P (3+2*r) l (by omega) hp
  have hmul : 2^l * 2^r ≤ 2^l * A.cap (3+2*r) (P 0) :=
    Nat.mul_le_mul_left _ hbase
  have hfinal := le_trans hmul hpairs
  have hpow : L/2 = l+r := by omega
  have hn : 3+2*r+2*l = 2+L := by omega
  have hi : 2*r+1+2*l = L := by omega
  change 2^l * 2^r ≤ A.cap (3+2*r+2*l)
      (fun s => A.forced s ∧ A.tailAt b 1 (2*r+1+2*l) s ∧ A.equalAt (2*l) s) at hfinal
  rw [hn, hi, ← heq] at hfinal
  rw [hpow, pow_add]
  exact hfinal

private def blockAt (b : Bool) (t x : ℕ) (s : S) : Prop :=
  ∀ i, i < t → A.F s (x+i) b

private theorem block_pair_shift {b c : Bool} {t x : ℕ} {s : S}
    (h : A.blockAt b t x s) (hd : x+t+1 ≤ A.D) :
    A.blockAt b t (x+2) (A.push c (A.push c s)) := by
  intro i hi
  have ht := A.pair_shift (h i hi) (by omega) c
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

private theorem block_packed [Fintype S] {b : Bool} {t L : ℕ}
    (hd : t+L ≤ A.D+1) :
    2^(L/2) ≤ A.cap (t+L) (fun s => A.forced s ∧ A.blockAt b t L s) := by
  obtain ⟨s, hs⟩ := A.constant b
  let r := L % 2
  let q := L / 2
  have hr : r ≤ 1 := by dsimp [r]; omega
  have hL : L = r + 2*q := by dsimp [r, q]; omega
  let P : ℕ → S → Prop := fun a s => A.forced s ∧ A.blockAt b t (r+2*a) s
  have h1 : 1 ≤ A.cap (t+r) (P 0) := by
    apply A.cap_one
    refine ⟨s, ⟨b, hs 0 (by omega)⟩, ?_⟩
    intro i hi
    apply hs
    omega
  have hp : ∀ a, a < q → ∀ c u, P a u → P (a+1) (A.push c (A.push c u)) := by
    intro a ha c u hu
    constructor
    · exact ⟨c, A.pair c u⟩
    · have hb := A.block_pair_shift hu.2 (c := c) (by omega)
      simpa [P, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_add] using hb
  have h2 := A.cap_pairs P (t+r) q (by omega) hp
  have h3 : 2^q * 1 ≤ 2^q * A.cap (t+r) (P 0) := Nat.mul_le_mul_left _ h1
  have h4 := le_trans h3 h2
  simpa [P, ← hL, q, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h4

private theorem cap_horizon [Fintype S] {n l : ℕ} {p : S → Prop} (h : n ≤ l) :
    A.cap n p ≤ A.cap l p := by
  apply A.cap_map id (by simp)
  intro s t hst
  obtain ⟨i, hi, b, hs, ht⟩ := hst
  exact ⟨i, lt_of_lt_of_le hi h, b, hs, ht⟩

private theorem star_packed [Fintype S] {b : Bool} {t L : ℕ} (hs : A.seed b t)
    (hd : t+1+L ≤ A.D) :
    2^(L/2) ≤ A.cap (t+2+L) (fun s => A.forced s ∧ A.tailAt b t L s) := by
  have h := A.tail_packed hs (L := L) (by omega)
  have h' := A.cap_horizon (n := t+1+L) (l := t+2+L)
    (p := fun s => A.forced s ∧ A.tailAt b t L s) (by omega)
  exact le_trans h h'

private theorem seed_mono {b : Bool} {t k : ℕ} (hs : A.seed b k) (ht : t ≤ k) :
    A.seed b t := by
  obtain ⟨s, h0, hr⟩ := hs
  refine ⟨s, h0, ?_⟩
  intro i h1 h2
  exact hr i h1 (by omega)

private theorem P_two [Fintype S] {b : Bool} (hs : A.seed b 1) (hd : 1 ≤ A.D) :
    2 ≤ A.P b 2 := by
  let p : S → Prop := fun s => A.front b s ∧ A.F s 1 b
  let q : S → Prop := fun s => A.front b s ∧ A.F s 1 (!b)
  obtain ⟨s, hc⟩ := A.constant b
  have hp : 1 ≤ A.cap 2 p := by
    apply A.cap_one
    exact ⟨s, hc 0 (by omega), hc 1 hd⟩
  obtain ⟨t, h0, h1⟩ := hs
  have hq : 1 ≤ A.cap 2 q := by
    apply A.cap_one
    refine ⟨t, h0, ?_⟩
    exact h1 1 (by omega) (by omega)
  have h := A.cap_add (n := 2) (p := p) (q := q) (z := A.front b)
    (fun _ h => h.1) (fun _ h => h.1) (by
      intro s t hs ht
      exact ⟨1, by omega, b, hs.2, ht.2⟩)
  change 2 ≤ A.cap 2 (A.front b)
  omega

private theorem cap_four [Fintype S] (hfalse : A.seed false 1) (htrue : A.seed true 1)
    (hd : 1 ≤ A.D) : 4 ≤ A.cap 2 A.forced := by
  have h0 := A.P_two hfalse hd
  have h1 := A.P_two htrue hd
  have ha := A.cap_any 2 (by omega)
  omega

private theorem P_even [Fintype S] {b : Bool} {q : ℕ}
    (hf : A.seed false 1) (ht : A.seed true 1)
    (hq : 1 ≤ q) (hd : 2*q ≤ A.D+1) : 2^q ≤ A.P b (2*q) := by
  have hd1 : 1 ≤ A.D := by omega
  by_cases hq1 : q = 1
  · subst q
    cases b with
    | false => simpa using A.P_two hf hd1
    | true => simpa using A.P_two ht hd1
  · let r := q-2
    have hq2 : q = r+2 := by dsimp [r]; omega
    let P : ℕ → S → Prop := fun _ => A.forced
    have hp : ∀ a, a < r → ∀ c s, P a s → P (a+1) (A.push c (A.push c s)) := by
      intro a ha c s hs
      exact ⟨c, A.pair c s⟩
    have h4 := A.cap_four hf ht hd1
    have hs := A.cap_pairs P 2 r (by omega) hp
    have hmul : 2^r * 4 ≤ 2^r * A.cap 2 (P 0) := Nat.mul_le_mul_left _ h4
    have hmany := le_trans hmul hs
    have hlast := A.cap_pair (n := 2+2*r) (p := A.forced) (q := A.front b)
      (by omega) b (by
        intro s hs
        exact A.pair b s)
    have hfin := le_trans hmany hlast
    have hn : 2+2*r+2 = 2*q := by omega
    change 2^r * 4 ≤ A.cap (2+2*r+2) (A.front b) at hfin
    rw [hn] at hfin
    change 2^q ≤ A.cap (2*q) (A.front b)
    simpa [hq2, pow_add] using hfin

open scoped BigOperators

private def runSum (d k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range k, 2^((d-(t+1))/2)

private theorem runSum_eq (m k : ℕ) (hk : k ≤ 2*m) :
    runSum (2*m) k + 2^((2*m-k)/2) + 2^((2*m-k+1)/2) = 2*2^m := by
  induction k with
  | zero =>
      have h1 : 2*m/2 = m := by omega
      have h2 : (2*m+1)/2 = m := by omega
      simp [runSum, h1, h2]
      omega
  | succ k ih =>
      have hk' : k ≤ 2*m := by omega
      have ih' := ih hk'
      let r := 2*m-(k+1)
      have h0 : 2*m-(k+1) = r := rfl
      have h1 : 2*m-k = r+1 := by dsimp [r]; omega
      have h2 : 2*m-k+1 = r+2 := by dsimp [r]; omega
      have h3 : (r+2)/2 = r/2+1 := by omega
      have hpow : 2^((r+2)/2) = 2 * 2^(r/2) := by
        rw [h3, pow_succ]
        ring
      have hsum : runSum (2*m) (k+1) = runSum (2*m) k + 2^(r/2) := by
        simp [runSum, Finset.sum_range_succ, h0]
      rw [hsum, h0]
      rw [h2, h1, hpow] at ih'
      omega

private theorem force_incompatible {s : S} {i : ℕ} {b : Bool}
    (h1 : A.F s i b) (h2 : A.F s i (!b)) : False := by
  have h := A.unique h1 h2
  cases b <;> simp at h

private def runFamily (b : Bool) (other t : ℕ) (s : S) : Prop :=
  A.forced s ∧ A.tailAt b t (A.D-t) s ∧
    (t = 1 ∧ other % 2 = 1 → A.equalAt (A.D-other-1) s)

private def runsFamily (b : Bool) (k other : ℕ) (s : S) : Prop :=
  ∃ t, 1 ≤ t ∧ t ≤ k ∧ A.runFamily b other t s

private def blockFamily (b : Bool) (k : ℕ) (s : S) : Prop :=
  A.forced s ∧ A.blockAt (!b) (k+1+k%2) (A.D-k-k%2) s

private def fullFamily (b : Bool) (k other : ℕ) (s : S) : Prop :=
  A.runsFamily b k other s ∨ A.blockFamily b k s

private def starFamily (b : Bool) (k : ℕ) (s : S) : Prop :=
  k%2 = 1 ∧ A.forced s ∧ A.tailAt b k (A.D-k-1) s

private theorem run_last {b : Bool} {other t : ℕ} {s : S}
    (h : A.runFamily b other t s) (ht : 1 ≤ t) (hd : t ≤ A.D) : A.F s A.D (!b) := by
  have ht' := h.2.1.2 t ht (le_refl t)
  have he : A.D-t+t = A.D := by omega
  simpa [he] using ht'

private theorem block_last {b : Bool} {k : ℕ} {s : S}
    (h : A.blockFamily b k s) (hd : k+k%2 ≤ A.D) : A.F s A.D (!b) := by
  have hb := h.2 (k+k%2) (by omega)
  have he : A.D-k-k%2+(k+k%2) = A.D := by omega
  simpa [he] using hb

private theorem run_disjoint {b : Bool} {other t u : ℕ} {s : S}
    (ht : A.runFamily b other t s) (hu : A.runFamily b other u s)
    (htu : t < u) (hd : u ≤ A.D) : False := by
  have h1 := ht.2.1.1
  have h2 := hu.2.1.2 (u-t) (by omega) (by omega)
  have he : A.D-u+(u-t) = A.D-t := by omega
  apply A.force_incompatible h1
  simpa [he] using h2

private theorem run_block_disjoint {b : Bool} {other t k : ℕ} {s : S}
    (ht : A.runFamily b other t s) (hb : A.blockFamily b k s)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hd : k+k%2 ≤ A.D) : False := by
  have h1 := ht.2.1.1
  have h2 := hb.2 (k+k%2-t) (by omega)
  have he : A.D-k-k%2+(k+k%2-t) = A.D-t := by omega
  apply A.force_incompatible h1
  simpa [he] using h2

private theorem full_last {b : Bool} {k other : ℕ} {s : S}
    (h : A.fullFamily b k other s) (hk : k ≤ A.D)
    (hodd : k+k%2 ≤ A.D) : A.F s A.D (!b) := by
  rcases h with h | h
  · obtain ⟨t, ht, htk, hf⟩ := h
    exact A.run_last hf ht (by omega)
  · exact A.block_last h hodd

private theorem size_sum_families [Fintype S] {ι : Type} [DecidableEq ι]
    (u : Finset ι) (p : ι → S → Prop)
    (hd : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ∀ s, p i s → p j s → False) :
    (∑ i ∈ u, size (p i)) ≤ size (fun s => ∃ i ∈ u, p i s) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert a u ha ih =>
      have hd' : ∀ i ∈ u, ∀ j ∈ u, i ≠ j → ∀ s, p i s → p j s → False := by
        intro i hi j hj hij s hpi hpj
        exact hd i (by simp [hi]) j (by simp [hj]) hij s hpi hpj
      have hi := ih hd'
      have hadd := size_add (p := p a) (q := fun s => ∃ i ∈ u, p i s)
        (z := fun s => ∃ i ∈ insert a u, p i s)
        (by intro s hs; exact ⟨a, by simp, hs⟩)
        (by intro s hs; obtain ⟨i, hi, hs⟩ := hs; exact ⟨i, by simp [hi], hs⟩)
        (by
          intro s hpa hp
          obtain ⟨i, hi, hpi⟩ := hp
          exact hd a (by simp) i (by simp [hi]) (by
            intro heq
            subst i
            exact ha hi) s hpa hpi)
      simp only [Finset.sum_insert ha]
      omega

private theorem run_family_lower [Fintype S] {b : Bool} {m k other t : ℕ}
    (hd : A.D = 2*m) (hm : 1 ≤ m) (hk : A.Maximal b k)
    (ho : other ≤ A.D) (ht : 1 ≤ t) (htk : t ≤ k) :
    2^((A.D-t)/2) ≤ size (A.runFamily b other t) := by
  have hseed : A.seed b t := A.seed_mono hk.yes htk
  have htk' : t ≤ A.D := le_trans htk hk.le
  by_cases hg : t = 1 ∧ other % 2 = 1
  · rcases hg with ⟨rfl, hodd⟩
    have hD : 2 ≤ A.D := by omega
    have hL : (A.D-1)%2 = 1 := by omega
    have heven : (A.D-other-1)%2 = 0 := by omega
    have hbound : A.D-other-1+1 ≤ A.D-1 := by omega
    have hh := A.tail1_guarded hseed (L := A.D-1) (h := A.D-other-1)
      (by omega) hL heven hbound
    have hcap : A.cap (2+(A.D-1))
      (fun s => A.forced s ∧ A.tailAt b 1 (A.D-1) s ∧ A.equalAt (A.D-other-1) s) ≤
        A.cap (2+(A.D-1)) (A.runFamily b other 1) := by
      apply A.cap_mono
      intro s hs
      exact ⟨hs.1, hs.2.1, fun _ => hs.2.2⟩
    have hsize := A.cap_size (2+(A.D-1)) (A.runFamily b other 1)
    exact le_trans hh (le_trans hcap hsize)
  · have hh := A.tail_packed hseed (L := A.D-t) (by omega)
    have hcap : A.cap (t+1+(A.D-t))
      (fun s => A.forced s ∧ A.tailAt b t (A.D-t) s) ≤
        A.cap (t+1+(A.D-t)) (A.runFamily b other t) := by
      apply A.cap_mono
      intro s hs
      exact ⟨hs.1, hs.2, fun hc => False.elim (hg hc)⟩
    exact le_trans hh (le_trans hcap (A.cap_size _ _))

private theorem block_family_lower [Fintype S] {b : Bool} {k : ℕ}
    (hk : k+k%2 ≤ A.D) :
    2^((A.D-k-k%2)/2) ≤ size (A.blockFamily b k) := by
  have hh := A.block_packed (b := !b) (t := k+1+k%2) (L := A.D-k-k%2)
    (by omega)
  exact le_trans hh (A.cap_size _ _)

private theorem star_family_lower [Fintype S] {b : Bool} {k : ℕ} (hk : A.Maximal b k)
    (hodd : k%2 = 1) (hd : k+1 ≤ A.D) :
    2^((A.D-k-1)/2) ≤ size (A.starFamily b k) := by
  have hh := A.star_packed hk.yes (L := A.D-k-1) (by omega)
  have hcap : A.cap (k+2+(A.D-k-1))
      (fun s => A.forced s ∧ A.tailAt b k (A.D-k-1) s) ≤
      A.cap (k+2+(A.D-k-1)) (A.starFamily b k) := by
    apply A.cap_mono
    intro s hs
    exact ⟨hodd, hs⟩
  exact le_trans hh (le_trans hcap (A.cap_size _ _))

private theorem runs_family_lower [Fintype S] {b : Bool} {m k other : ℕ}
    (hd : A.D = 2*m) (hm : 1 ≤ m) (hk : A.Maximal b k)
    (ho : other ≤ A.D) : runSum A.D k ≤ size (A.runsFamily b k other) := by
  classical
  let p : ℕ → S → Prop := fun t => A.runFamily b other (t+1)
  have hdisj : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k,
      i ≠ j → ∀ s, p i s → p j s → False := by
    intro i hi j hj hij s hs ht
    have hi' : i+1 ≤ k := by have := Finset.mem_range.mp hi; omega
    have hj' : j+1 ≤ k := by have := Finset.mem_range.mp hj; omega
    have hkle := hk.le
    rcases lt_or_gt_of_ne hij with h | h
    · exact A.run_disjoint hs ht (by omega) (by omega)
    · exact A.run_disjoint ht hs (by omega) (by omega)
  have hsum := size_sum_families (Finset.range k) p hdisj
  have hbound : (∑ t ∈ Finset.range k, 2^((A.D-(t+1))/2)) ≤
      ∑ t ∈ Finset.range k, size (p t) := by
    apply Finset.sum_le_sum
    intro t ht
    exact A.run_family_lower hd hm hk ho (by omega) (by
      have := Finset.mem_range.mp ht
      omega)
  have hmono : size (fun s => ∃ i ∈ Finset.range k, p i s) ≤
      size (A.runsFamily b k other) := by
    apply size_mono
    intro s hs
    obtain ⟨i, hi, hs⟩ := hs
    exact ⟨i+1, by omega, by have := Finset.mem_range.mp hi; omega, hs⟩
  exact le_trans hbound (le_trans hsum hmono)

private theorem full_family_lower [Fintype S] {b : Bool} {m k other : ℕ}
    (hd : A.D = 2*m) (hm : 1 ≤ m) (hk : A.Maximal b k) (ho : other ≤ A.D) :
    runSum A.D k + 2^((A.D-k-k%2)/2) ≤ size (A.fullFamily b k other) := by
  have hkle := hk.le
  have heven : k+k%2 ≤ A.D := by omega
  have hr := A.runs_family_lower hd hm hk ho
  have hb := A.block_family_lower (b := b) heven
  have ha := size_add (p := A.runsFamily b k other) (q := A.blockFamily b k)
    (z := A.fullFamily b k other)
    (by intro s hs; exact Or.inl hs)
    (by intro s hs; exact Or.inr hs)
    (by
      intro s hs hb
      obtain ⟨t, ht, hk', hr⟩ := hs
      exact A.run_block_disjoint hr hb ht hk' heven)
  omega

private theorem side_lower [Fintype S] {b : Bool} {m k other : ℕ}
    (hd : A.D = 2*m) (hm : 1 ≤ m) (hk : A.Maximal b k)
    (ho : other ≤ A.D) (hf : A.seed false 1) (ht : A.seed true 1) :
    2*2^m ≤ size (A.fullFamily b k other) + size (A.starFamily b k) +
      size (A.gap b) + 1 := by
  have hkle := hk.le
  have hfull := A.full_family_lower hd hm hk ho
  have hsum := runSum_eq m k (by omega)
  rw [← hd] at hsum
  have hmod : k%2 = 0 ∨ k%2 = 1 := by omega
  rcases hmod with heven | hodd
  · let q := (A.D-k)/2
    have hD : A.D-k = 2*q := by dsimp [q]; omega
    have hcount : (A.D-k)/2 = q := rfl
    have hceil : (A.D-k+1)/2 = q := by omega
    have hblock : (A.D-k-k%2)/2 = q := by simp [heven, q]
    rw [hcount, hceil] at hsum
    rw [hblock] at hfull
    by_cases hlt : k < A.D
    · have hq : 1 ≤ q := by omega
      have hp := A.P_even (b := !b) hf ht hq (by omega)
      have hg := A.switch_bound hk hlt
      have hg' : 2^q ≤ size (A.gap b) := by
        rw [hD] at hg
        exact le_trans hp hg
      omega
    · have hkD : k = A.D := by omega
      have hq : q = 0 := by dsimp [q]; omega
      rw [hq] at hfull hsum
      norm_num at hfull hsum ⊢
      omega
  · let q := (A.D-k-1)/2
    have hD : A.D-k = 2*q+1 := by dsimp [q]; omega
    have hcount : (A.D-k)/2 = q := by omega
    have hceil : (A.D-k+1)/2 = q+1 := by omega
    have hblock : (A.D-k-k%2)/2 = q := by simp [hodd, q]
    have hlt : k < A.D := by omega
    have hstar := A.star_family_lower hk hodd (by omega)
    have hp := A.P_base (!b) (A.D-k) (by omega) (by omega)
    have hg := A.switch_bound hk hlt
    have hg' : 2^q ≤ size (A.gap b) := by
      exact le_trans hp hg
    have hpow : 2^(q+1) = 2*2^q := by rw [pow_succ]; ring
    rw [hcount, hceil, hpow] at hsum
    rw [hblock] at hfull
    change 2^q ≤ size (A.starFamily b k) at hstar
    omega

private theorem star_last {b : Bool} {k : ℕ} {s : S}
    (h : A.starFamily b k s) (hk : 1 ≤ k) (hd : k+1 ≤ A.D) :
    A.F s (A.D-1) (!b) := by
  have hs := h.2.2.2 k hk (le_refl k)
  have he : A.D-k-1+k = A.D-1 := by omega
  simpa [he] using hs

private theorem star_full_same {b : Bool} {k other : ℕ} {s : S}
    (hs : A.starFamily b k s) (hf : A.fullFamily b k other s)
    (hk : 1 ≤ k) (hd : k+1 ≤ A.D) : False := by
  rcases hf with hr | hb
  · obtain ⟨t, ht, htk, hr⟩ := hr
    have h1 := hr.2.1.1
    have h2 := hs.2.2.2 (k+1-t) (by omega) (by omega)
    have he : A.D-k-1+(k+1-t) = A.D-t := by omega
    apply A.force_incompatible h1
    simpa [he] using h2
  · have h1 := hs.2.2.1
    have h2 := hb.2 0 (by omega)
    have he : A.D-k-k%2+0 = A.D-k-1 := by rw [hs.1]; omega
    apply A.force_incompatible h1
    simpa [he] using h2

private theorem star_full_opposite {b : Bool} {k l : ℕ} {s : S}
    (hs : A.starFamily b k s) (hf : A.fullFamily (!b) l k s)
    (hk : 1 ≤ k) (hd : k+1 ≤ A.D) (hl : 1 ≤ l)
    (hld : l+l%2 ≤ A.D) : False := by
  rcases hf with hr | hb
  · obtain ⟨t, ht, htl, hr⟩ := hr
    by_cases h1 : t = 1
    · subst t
      have hguard := hr.2.2 ⟨rfl, hs.1⟩
      obtain ⟨c, hc1, hc2⟩ := hguard
      have hstar1 := hs.2.2.1
      have heq : b = c := A.unique hstar1 hc1
      subst c
      have hstar2 := hs.2.2.2 1 (by omega) (by omega)
      have hc2' : A.F s (A.D-k-1+1) b := hc2
      exact A.force_incompatible hc2' hstar2
    · have ht2 : 2 ≤ t := by omega
      have hrun := hr.2.1.2 (t-1) (by omega) (by omega)
      have he : A.D-t+(t-1) = A.D-1 := by omega
      have hrun' : A.F s (A.D-1) b := by simpa [he] using hrun
      exact A.force_incompatible hrun' (A.star_last hs hk hd)
  · have hblock := hb.2 (l+l%2-1) (by omega)
    have he : A.D-l-l%2+(l+l%2-1) = A.D-1 := by omega
    have hblock' : A.F s (A.D-1) b := by simpa [he] using hblock
    exact A.force_incompatible hblock' (A.star_last hs hk hd)

private theorem star_opposite {b : Bool} {k l : ℕ} {s : S}
    (h1 : A.starFamily b k s) (h2 : A.starFamily (!b) l s)
    (hk : 1 ≤ k) (hk' : k+1 ≤ A.D)
    (hl : 1 ≤ l) (hl' : l+1 ≤ A.D) : False := by
  have h1' := A.star_last h1 hk hk'
  have h2' : A.F s (A.D-1) b := by simpa using A.star_last h2 hl hl'
  exact A.force_incompatible h2' h1'

private def positiveForced (b : Bool) (k other : ℕ) (s : S) : Prop :=
  A.fullFamily b k other s ∨ A.starFamily b k s

private def positiveBranch (b : Bool) (k other : ℕ) (s : S) : Prop :=
  A.positiveForced b k other s ∨ A.gap b s

private theorem full_forced {b : Bool} {k other : ℕ} {s : S}
    (h : A.fullFamily b k other s) : A.forced s := by
  rcases h with hr | hb
  · obtain ⟨_, _, _, hr⟩ := hr
    exact hr.1
  · exact hb.1

private theorem positive_forced {b : Bool} {k other : ℕ} {s : S}
    (h : A.positiveForced b k other s) : A.forced s := by
  rcases h with hf | hs
  · exact A.full_forced hf
  · exact hs.2.1

private theorem positive_branch_lower [Fintype S] {b : Bool} {m k other : ℕ}
    (hd : A.D = 2*m) (hk : 1 ≤ k) (hkd : k ≤ A.D) :
    size (A.fullFamily b k other) + size (A.starFamily b k) + size (A.gap b) ≤
      size (A.positiveBranch b k other) := by
  have hfs := size_add (p := A.fullFamily b k other) (q := A.starFamily b k)
    (z := A.positiveForced b k other)
    (by intro s hs; exact Or.inl hs)
    (by intro s hs; exact Or.inr hs)
    (by
      intro s hf hs
      have hodd := hs.1
      exact A.star_full_same hs hf hk (by omega))
  have hfg := size_add (p := A.positiveForced b k other) (q := A.gap b)
    (z := A.positiveBranch b k other)
    (by intro s hs; exact Or.inl hs)
    (by intro s hs; exact Or.inr hs)
    (by
      intro s hf hg
      obtain ⟨c, hc⟩ := A.positive_forced hf
      exact hg.1 c hc)
  omega

private theorem positive_branch_disjoint {b : Bool} {m k l : ℕ} {s : S}
    (hd : A.D = 2*m) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hkd : k ≤ A.D) (hld : l ≤ A.D)
    (h1 : A.positiveBranch b k l s) (h2 : A.positiveBranch (!b) l k s) : False := by
  have hkmod : k+k%2 ≤ A.D := by omega
  have hlmod : l+l%2 ≤ A.D := by omega
  rcases h1 with hf1 | hg1
  · rcases h2 with hf2 | hg2
    · rcases hf1 with hfull1 | hstar1
      · rcases hf2 with hfull2 | hstar2
        · have ha := A.full_last hfull1 hkd hkmod
          have hb : A.F s A.D b := by simpa using A.full_last hfull2 hld hlmod
          exact A.force_incompatible hb ha
        · have hstarodd := hstar2.1
          have hfull' : A.fullFamily (!(!b)) k l s := by simpa using hfull1
          exact A.star_full_opposite hstar2 hfull' hl (by omega) hk hkmod
      · rcases hf2 with hfull2 | hstar2
        · have hstarodd := hstar1.1
          exact A.star_full_opposite hstar1 hfull2 hk (by omega) hl hlmod
        · have hodd1 := hstar1.1
          have hodd2 := hstar2.1
          exact A.star_opposite hstar1 hstar2 hk (by omega) hl (by omega)
    · obtain ⟨c, hc⟩ := A.positive_forced hf1
      exact hg2.1 c hc
  · rcases h2 with hf2 | hg2
    · obtain ⟨c, hc⟩ := A.positive_forced hf2
      exact hg1.1 c hc
    · have h2' : A.F s 1 b := by simpa using hg2.2
      exact A.force_incompatible h2' hg1.2

theorem both_positive [Fintype S] {m i j : ℕ} (hd : A.D = 2*m) (hm : 2 ≤ m)
    (hi : A.Maximal false i) (hj : A.Maximal true j) (pi : 0 < i) (pj : 0 < j) :
    4*2^m ≤ Fintype.card S + 2 := by
  have hfi : A.seed false 1 := A.seed_mono hi.yes (by omega)
  have hfj : A.seed true 1 := A.seed_mono hj.yes (by omega)
  have hlo := A.side_lower hd (by omega) hi hj.le hfi hfj
  have hhi := A.side_lower hd (by omega) hj hi.le hfi hfj
  have hb0 := A.positive_branch_lower (b := false) (other := j) hd (by omega) hi.le
  have hb1 := A.positive_branch_lower (b := true) (other := i) hd (by omega) hj.le
  have hadd := size_add (p := A.positiveBranch false i j) (q := A.positiveBranch true j i)
    (z := fun _ : S => True)
    (by simp) (by simp)
    (by
      intro s h1 h2
      exact A.positive_branch_disjoint hd (by omega) (by omega) hi.le hj.le h1 h2)
  have hsize : size (fun _ : S => True) = Fintype.card S := by
    classical
    simp [size]
  rw [hsize] at hadd
  omega

end
end TaskMemManuscript.Pair.System
