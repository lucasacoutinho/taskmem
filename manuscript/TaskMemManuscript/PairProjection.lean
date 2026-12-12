import TaskMemManuscript.PairPacking

/-!
When neither direction admits an immediate turn, partition the even-position
digits by their penultimate bit. The two first-turn seeds improve disjoint
parts of this partition. The even and odd projections together recover the
deficit in the count of classes with a gap.
-/
namespace TaskMemManuscript.Pair.System
open Finset
noncomputable section

variable {S : Type} [Fintype S] (A : System S)

/-- Even-position digits are fixed or free, but always forced. -/
private def digitAt (A : System S) (o : Option Bool) (i : ℕ) (s : S) : Prop :=
  match o with
  | some b => A.F s i b
  | none => ∃ b, A.F s i b

private def patternAt (A : System S) : List (Option Bool) → ℕ → S → Prop
  | [], _, _ => True
  | x :: xs, i, s => digitAt A x i s ∧ patternAt A xs (i+2) s

private def pattern (A : System S) (xs : List (Option Bool)) (s : S) : Prop :=
  patternAt A xs 0 s

private def freeDigits : List (Option Bool) → ℕ
  | [] => 0
  | none :: xs => freeDigits xs + 1
  | some _ :: xs => freeDigits xs

omit [Fintype S] in
private theorem shift_pattern (xs : List (Option Bool)) (i : ℕ) (s : S)
    (c : Bool) (h : patternAt A xs i s) (hd : i + 2 * xs.length ≤ A.D) :
    patternAt A xs (i+2) (A.push c (A.push c s)) := by
  induction xs generalizing i with
  | nil => simp [patternAt]
  | cons x xs ih =>
    simp only [patternAt] at h ⊢
    constructor
    · cases x with
      | none =>
        obtain ⟨b, hb⟩ := h.1
        exact ⟨b, A.shift (A.shift hb (by simp at hd; omega) c) (by simp at hd; omega) c⟩
      | some b =>
        exact A.shift (A.shift h.1 (by simp at hd; omega) c) (by simp at hd; omega) c
    · apply ih (i+2) h.2
      simp at hd ⊢
      omega

omit [Fintype S] in
private theorem pattern_cons (x : Option Bool) (xs : List (Option Bool))
    (s : S) (c : Bool) (h : pattern A xs s)
    (hd : 2 * xs.length ≤ A.D)
    (hx : x = none ∨ x = some c) :
    pattern A (x :: xs) (A.push c (A.push c s)) := by
  simp only [pattern, patternAt]
  constructor
  · rcases hx with rfl | rfl
    · exact ⟨c, A.pair c s⟩
    · exact A.pair c s
  · exact shift_pattern A xs 0 s c h (by omega)

omit [Fintype S] in
private theorem front_exists (b : Bool) : ∃ s, A.front b s := by
  obtain ⟨s, hs⟩ := A.constant b
  exact ⟨s, hs 0 (Nat.zero_le _)⟩

private theorem pattern_single_some (b : Bool) :
    1 ≤ A.cap 1 (pattern A [some b]) := by
  apply A.cap_one
  obtain ⟨s, hs⟩ := front_exists A b
  exact ⟨s, by simpa [pattern, patternAt, digitAt, front] using hs⟩

private theorem pattern_single_none : 2 ≤ A.cap 1 (pattern A [none]) := by
  have hf := pattern_single_some A false
  have ht := pattern_single_some A true
  have hh := A.cap_add
    (p := pattern A [some false]) (q := pattern A [some true])
    (z := pattern A [none]) (n := 1)
    (by intro s hs; simpa [pattern, patternAt, digitAt] using (show ∃ b, A.F s 0 b from ⟨false, hs.1⟩))
    (by intro s hs; simpa [pattern, patternAt, digitAt] using (show ∃ b, A.F s 0 b from ⟨true, hs.1⟩))
    (by
      intro s t hs ht
      exact ⟨0, by omega, false, hs.1, ht.1⟩)
  omega

private theorem pattern_bound (xs : List (Option Bool)) (hne : xs ≠ [])
    (hd : 2 * xs.length ≤ A.D+2) :
    2 ^ freeDigits xs ≤ A.cap (2 * xs.length-1) (pattern A xs) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases x with
      | none => simpa [freeDigits] using pattern_single_none A
      | some b => simpa [freeDigits] using pattern_single_some A b
    | cons y ys =>
      have hd' : 2 * (y :: ys).length ≤ A.D+2 := by simp at hd ⊢; omega
      have hi := ih (by simp) hd'
      have hn : (2 * (y :: ys).length-1)+2 ≤ A.D+1 := by simp at hd ⊢; omega
      have hlen : (2 * (y :: ys).length-1)+2 = 2 * (x :: y :: ys).length-1 := by simp; omega
      cases x with
      | none =>
        have h := A.cap_double (n := 2 * (y :: ys).length-1)
          (p := pattern A (y :: ys)) (q := pattern A (none :: y :: ys)) hn
          (by intro c s hs; exact pattern_cons A none (y :: ys) s c hs (by simp at hd ⊢; omega) (Or.inl rfl))
        simp only [freeDigits, pow_succ] at *
        rw [← hlen]
        nlinarith
      | some b =>
        have h := A.cap_pair (n := 2 * (y :: ys).length-1)
          (p := pattern A (y :: ys)) (q := pattern A (some b :: y :: ys)) hn b
          (by intro s hs; exact pattern_cons A (some b) (y :: ys) s b hs (by simp at hd ⊢; omega) (Or.inr rfl))
        simp only [freeDigits]
        rw [← hlen]
        omega

omit [Fintype S] in
private theorem pattern_get (xs : List (Option Bool)) (i k : ℕ) (s : S) (b : Bool)
    (h : patternAt A xs i s) (hg : xs[k]? = some (some b)) : A.F s (i+2*k) b := by
  induction xs generalizing i k with
  | nil => simp at hg
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst x
      simpa [patternAt, digitAt] using h.1
    | succ k =>
      have hg' : xs[k]? = some (some b) := by simpa using hg
      have hh := ih (i+2) k h.2 hg'
      convert hh using 1; omega

private theorem free_append (xs ys : List (Option Bool)) :
    freeDigits (xs ++ ys) = freeDigits xs + freeDigits ys := by
  induction xs with
  | nil => simp [freeDigits]
  | cons x xs ih => cases x <;> simp [freeDigits, ih, Nat.add_comm, Nat.add_left_comm]

private theorem free_replicate_some (k : ℕ) (b : Bool) :
    freeDigits (List.replicate k (some b)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, freeDigits, ih]

private theorem free_replicate_none (k : ℕ) :
    freeDigits (List.replicate k none) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, freeDigits, ih]

private def prefixClass (h j : ℕ) (b c : Bool) (s : S) : Prop :=
  A.front c s ∧ A.F s (2*h) b ∧ ∀ k, 1 ≤ k → k < j → A.F s (2*k) b

private def siblingPattern (h j : ℕ) (b c : Bool) : List (Option Bool) :=
  [some c] ++ List.replicate (j-1) (some b) ++ [some (!b)] ++
    List.replicate (h-j-1) none ++ [some b, none]

omit [Fintype S] in
private theorem sibling_properties (h j : ℕ) (b c : Bool) (hj : 1 ≤ j) (jh : j < h) :
    (siblingPattern h j b c).length = h+2 ∧
    freeDigits (siblingPattern h j b c) = h-j ∧
    ∀ s, pattern A (siblingPattern h j b c) s →
      prefixClass A h j b c s ∧ A.F s (2*j) (!b) := by
  have hj1 : j-1+1 = j := by omega
  have hdiff : j+1+(h-j-1) = h := by omega
  constructor
  · simp [siblingPattern]
    omega
  constructor
  · simp [siblingPattern, free_append, freeDigits, free_replicate_some, free_replicate_none]
    omega
  · intro s hs
    have hg0 : (siblingPattern h j b c)[0]? = some (some c) := by simp [siblingPattern]
    have hgj : (siblingPattern h j b c)[j]? = some (some (!b)) := by
      simp [siblingPattern, List.getElem?_cons, show j ≠ 0 by omega]
    have hgh : (siblingPattern h j b c)[h]? = some (some b) := by
      simp [siblingPattern, List.getElem?_cons, List.getElem?_append,
        show h ≠ 0 by omega, show ¬ (h-1 < j-1) by omega,
        show h-1-(j-1) ≠ 0 by omega, show ¬ (h-1-(j-1)-1 < h-j-1) by omega]
      omega
    have hgk : ∀ k, 1 ≤ k → k < j →
        (siblingPattern h j b c)[k]? = some (some b) := by
      intro k hk kj
      simp [siblingPattern, List.getElem?_cons, List.getElem?_append,
        show k ≠ 0 by omega, show k-1 < j-1 by omega]
    have h0 := pattern_get A _ 0 0 s c hs hg0
    have hfj := pattern_get A _ 0 j s (!b) hs hgj
    have hfh := pattern_get A _ 0 h s b hs hgh
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · simpa [front] using h0
      · simpa using hfh
      · intro k hk kj
        simpa using pattern_get A _ 0 k s b hs (hgk k hk kj)
    · simpa using hfj

private theorem sibling_bound (h j : ℕ) (b c : Bool) (hj : 1 ≤ j) (jh : j < h)
    (hd : 2*(h+2) ≤ A.D+2) :
    2^(h-j) ≤ A.cap (2*(h+2)-1)
      (fun s => prefixClass A h j b c s ∧ A.F s (2*j) (!b)) := by
  obtain ⟨hlen, hfree, hp⟩ := sibling_properties A h j b c hj jh
  have hne : siblingPattern h j b c ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  have hh := pattern_bound A (siblingPattern h j b c) hne (by rw [hlen]; exact hd)
  rw [hlen, hfree] at hh
  exact hh.trans (A.cap_mono hp)

private theorem cap_length {p : S → Prop} {n l : ℕ} (h : n ≤ l) :
    A.cap n p ≤ A.cap l p := by
  exact A.cap_map id (by intro s hs; exact hs) (by
    intro s t ht
    obtain ⟨i, hi, b, hs, ht⟩ := ht
    exact ⟨i, lt_of_lt_of_le hi h, b, hs, ht⟩)

private theorem prefix_step (h j n : ℕ) (b c : Bool) (hj : 1 ≤ j) (jh : j < h)
    (hd : 2*(h+2) ≤ A.D+2) (hn : 2*(h+2)-1 ≤ n) :
    A.cap n (prefixClass A h (j+1) b c) + 2^(h-j) ≤
      A.cap n (prefixClass A h j b c) := by
  have hs := sibling_bound A h j b c hj jh hd
  have hs' := hs.trans (cap_length A hn)
  have ha := A.cap_add
    (n := n) (p := prefixClass A h (j+1) b c)
    (q := fun s => prefixClass A h j b c s ∧ A.F s (2*j) (!b))
    (z := prefixClass A h j b c)
    (by
      intro s hs
      refine ⟨hs.1, hs.2.1, ?_⟩
      intro k hk kj
      exact hs.2.2 k hk (by omega))
    (by intro s hs; exact hs.1)
    (by
      intro s t hs ht
      exact ⟨2*j, by omega, b, hs.2.2 j hj (by omega), ht.2⟩)
  omega

/-- Restore the untouched branches around the selected replacement block. -/
private theorem prefix_fill_aux (h t n : ℕ) (b c : Bool) (ht : t < h)
    (hd : 2*(h+2) ≤ A.D+2) (hn : 2*(h+2)-1 ≤ n) :
    A.cap n (prefixClass A h h b c) + 2^(t+1) ≤
      A.cap n (prefixClass A h (h-t) b c) + 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp := ih (by omega)
    have hs := prefix_step A h (h-(t+1)) n b c (by omega) (by omega) hd hn
    have he : h - (h-(t+1)) = t+1 := by omega
    have hh : h-(t+1)+1 = h-t := by omega
    rw [he, hh] at hs
    have hpow : 2^(t+1+1) = 2*2^(t+1) := by rw [pow_succ]; omega
    rw [hpow]
    omega

private theorem prefix_fill (h n : ℕ) (b c : Bool) (hpos : 1 ≤ h)
    (hd : 2*(h+2) ≤ A.D+2) (hn : 2*(h+2)-1 ≤ n) :
    A.cap n (prefixClass A h h b c) + 2^h ≤
      A.cap n (prefixClass A h 1 b c) + 2 := by
  have hfill := prefix_fill_aux A h (h-1) n b c (by omega) hd hn
  have h1 : h-1+1 = h := by omega
  have h2 : h-(h-1) = 1 := by omega
  simpa [h1, h2] using hfill

omit [Fintype S] in
private theorem run_take {s : S} {b : Bool} {r t : ℕ} (h : r ≤ t)
    (ht : A.run s b 0 t) : A.run s b 0 r := by
  intro j hj hjr
  exact ht j hj (by omega)

/-- A turn, its longer repetitions, and a constant history conflict in order. -/
private theorem turn_ladder (b : Bool) (r k : ℕ) (hr : 0 < r)
    (hd : r+k ≤ A.D) (ht : A.turn b r) :
    k+2 ≤ A.cap (r+k+1) (fun s => A.run s b 0 r) := by
  induction k generalizing r with
  | zero =>
    obtain ⟨s, hs⟩ := ht
    have h1 : 1 ≤ A.cap (r+1) (fun s => A.run s b 0 r ∧ A.F s r (!b)) :=
      A.cap_one ⟨s, hs⟩
    obtain ⟨t, ht⟩ := A.constant b
    have ht' : A.run t b 0 (r+1) := by
      intro j _ hj
      exact ht j (by omega)
    have h2 : 1 ≤ A.cap (r+1) (fun s => A.run s b 0 (r+1)) := A.cap_one ⟨t, ht'⟩
    have ha := A.cap_add
      (n := r+1) (p := fun s => A.run s b 0 r ∧ A.F s r (!b))
      (q := fun s => A.run s b 0 (r+1)) (z := fun s => A.run s b 0 r)
      (by intro s hs; exact hs.1)
      (by intro s hs; exact run_take A (by omega) hs)
      (by
        intro s t hs ht
        exact ⟨r, by omega, !b, hs.2, by simpa using ht r (by omega) (by omega)⟩)
    simpa using (show 2 ≤ A.cap (r+1) (fun s => A.run s b 0 r) by omega)
  | succ k ih =>
    have ht' : A.turn b (r+1) := A.turn_succ ht hr (by omega)
    have htail := ih (r+1) (by omega) (by omega) ht'
    have heq : r+1+k+1 = r+(k+1)+1 := by omega
    rw [heq] at htail
    obtain ⟨s, hs⟩ := ht
    have h1 : 1 ≤ A.cap (r+(k+1)+1)
        (fun s => A.run s b 0 r ∧ A.F s r (!b)) := A.cap_one ⟨s, hs⟩
    have ha := A.cap_add
      (n := r+(k+1)+1) (p := fun s => A.run s b 0 r ∧ A.F s r (!b))
      (q := fun s => A.run s b 0 (r+1)) (z := fun s => A.run s b 0 r)
      (by intro s hs; exact hs.1)
      (by intro s hs; exact run_take A (by omega) hs)
      (by
        intro s t hs ht
        exact ⟨r, by omega, !b, hs.2, by simpa using ht r (by omega) (by omega)⟩)
    omega

omit [Fintype S] in
private theorem run_in_prefix (h : ℕ) (b : Bool) (s : S)
    (hs : A.run s b 0 (2*h+1)) : prefixClass A h h b b s := by
  refine ⟨?_, ?_, ?_⟩
  · exact hs 0 (by omega) (by omega)
  · exact hs (2*h) (by omega) (by omega)
  · intro k _ kh
    exact hs (2*k) (by omega) (by omega)

private theorem odd_row (h : ℕ) (b : Bool) (hpos : 1 ≤ h)
    (hd : 2*h+2 ≤ A.D) (ht : A.turn b (2*h+1)) :
    2^h+1 ≤ A.cap (2*h+3) (prefixClass A h 1 b b) := by
  have hl := turn_ladder A b (2*h+1) 1 (by omega) (by omega) ht
  have hl' : 3 ≤ A.cap (2*h+3) (prefixClass A h h b b) := by
    have h3 : 3 ≤ A.cap (2*h+3) (fun s => A.run s b 0 (2*h+1)) := by simpa using hl
    exact h3.trans (A.cap_mono (run_in_prefix A h b))
  have hf := prefix_fill A h (2*h+3) b b hpos (by omega) (by omega)
  omega

private theorem even_first_row (h : ℕ) (b : Bool) (hpos : 1 ≤ h)
    (hd : 2*h+3 ≤ A.D) (ht : A.turn b (2*h+1)) :
    2^h+2 ≤ A.cap (2*h+4) (prefixClass A h 1 b b) := by
  have hl := turn_ladder A b (2*h+1) 2 (by omega) (by omega) ht
  have hl' : 4 ≤ A.cap (2*h+4) (prefixClass A h h b b) := by
    have h4 : 4 ≤ A.cap (2*h+4) (fun s => A.run s b 0 (2*h+1)) := by simpa using hl
    exact h4.trans (A.cap_mono (run_in_prefix A h b))
  have hf := prefix_fill A h (2*h+4) b b hpos (by omega) (by omega)
  omega

omit [Fintype S] in
private theorem pattern_get_any (xs : List (Option Bool)) (i k : ℕ) (s : S) (o : Option Bool)
    (h : patternAt A xs i s) (hg : xs[k]? = some o) : digitAt A o (i+2*k) s := by
  induction xs generalizing i k with
  | nil => simp at hg
  | cons x xs ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      subst x
      simpa [patternAt] using h.1
    | succ k =>
      have hg' : xs[k]? = some o := by simpa using hg
      have hh := ih (i+2) k h.2 hg'
      convert hh using 1; omega

private def corePattern (h : ℕ) (b c : Bool) (o : Option Bool) : List (Option Bool) :=
  [some c] ++ List.replicate h (some b) ++ [o]

omit [Fintype S] in
private theorem core_properties (h : ℕ) (b c : Bool) (o : Option Bool) (hpos : 1 ≤ h) :
    (corePattern h b c o).length = h+2 ∧
    freeDigits (corePattern h b c o) = (if o = none then 1 else 0) ∧
    ∀ s, pattern A (corePattern h b c o) s →
      prefixClass A h h b c s ∧ digitAt A o (2*(h+1)) s := by
  constructor
  · simp [corePattern]
  constructor
  · cases o <;> simp [corePattern, free_append, freeDigits, free_replicate_some]
  · intro s hs
    have hg0 : (corePattern h b c o)[0]? = some (some c) := by simp [corePattern]
    have hgk : ∀ k, 1 ≤ k → k ≤ h →
        (corePattern h b c o)[k]? = some (some b) := by
      intro k hk kh
      simp [corePattern, List.getElem?_cons, List.getElem?_append,
        show k ≠ 0 by omega, show k-1 < h by omega]
    have hgo : (corePattern h b c o)[h+1]? = some o := by
      simp [corePattern]
    have h0 := pattern_get A _ 0 0 s c hs hg0
    have hl := pattern_get_any A _ 0 (h+1) s o hs hgo
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · simpa [front] using h0
      · simpa using pattern_get A _ 0 h s b hs (hgk h hpos (by omega))
      · intro k hk kh
        simpa using pattern_get A _ 0 k s b hs (hgk k hk (by omega))
    · simpa using hl

private theorem core_none (h n : ℕ) (b c : Bool) (hpos : 1 ≤ h)
    (hd : 2*(h+2) ≤ A.D+2) (hn : 2*(h+2)-1 ≤ n) :
    2 ≤ A.cap n (prefixClass A h h b c) := by
  obtain ⟨hlen, hfree, hp⟩ := core_properties A h b c none hpos
  have hne : corePattern h b c none ≠ [] := by
    intro heq; rw [heq] at hlen; simp at hlen
  have hh := pattern_bound A (corePattern h b c none) hne (by rw [hlen]; exact hd)
  rw [hlen, hfree] at hh
  simp only [↓reduceIte, pow_one] at hh
  exact (hh.trans (A.cap_mono (by intro s hs; exact (hp s hs).1))).trans (cap_length A hn)

private theorem core_opposite_last (h n : ℕ) (b c : Bool) (hpos : 1 ≤ h)
    (hd : 2*(h+2) ≤ A.D+2) (hn : 2*(h+2)-1 ≤ n) :
    1 ≤ A.cap n (fun s => prefixClass A h h b c s ∧ A.F s (2*(h+1)) (!b)) := by
  obtain ⟨hlen, hfree, hp⟩ := core_properties A h b c (some (!b)) hpos
  have hne : corePattern h b c (some (!b)) ≠ [] := by
    intro heq; rw [heq] at hlen; simp at hlen
  have hh := pattern_bound A (corePattern h b c (some (!b))) hne (by rw [hlen]; exact hd)
  rw [hlen, hfree] at hh
  simp only [reduceCtorEq, ↓reduceIte, pow_zero] at hh
  apply hh.trans
  exact (A.cap_mono (by intro s hs; exact hp s hs)).trans (cap_length A hn)

private theorem core_baseline (h n : ℕ) (b c : Bool) (hpos : 1 ≤ h)
    (hd : 2*(h+2) ≤ A.D+2) (hn : 2*(h+2)-1 ≤ n) :
    2^h ≤ A.cap n (prefixClass A h 1 b c) := by
  have h1 := core_none A h n b c hpos hd hn
  have h2 := prefix_fill A h n b c hpos hd hn
  omega

private theorem even_second_row (h : ℕ) (b : Bool) (hpos : 1 ≤ h)
    (hd : 2*h+3 ≤ A.D) (ht : A.turn b (2*h+1)) :
    2^h+1 ≤ A.cap (2*h+4) (prefixClass A h 1 b (!b)) := by
  have hl := turn_ladder A b (2*h+1) 0 (by omega) (by omega) ht
  have h2 : 2 ≤ A.cap (2*h+2) (fun s => A.run s b 0 (2*h+1)) := by simpa using hl
  have hp := A.cap_pair (n := 2*h+2) (p := fun s => A.run s b 0 (2*h+1))
    (q := fun s => prefixClass A h h b (!b) s ∧ A.F s (2*(h+1)) b)
    (by omega) (!b) (by
      intro s hs
      have hh : ∀ k, k < 2*h+1 → A.F (A.push (!b) (A.push (!b) s)) (k+2) b := by
        intro k hk
        exact A.shift (A.shift (hs k (by omega) (by omega)) (by omega) (!b)) (by omega) (!b)
      refine ⟨⟨A.pair (!b) s, ?_, ?_⟩, ?_⟩
      · have := hh (2*h-2) (by omega)
        convert this using 1; omega
      · intro k hk kh
        have := hh (2*k-2) (by omega)
        convert this using 1; omega
      · have := hh (2*h) (by omega)
        convert this using 1)
  have h2' : 2 ≤ A.cap (2*h+4)
      (fun s => prefixClass A h h b (!b) s ∧ A.F s (2*(h+1)) b) := by
    have he : 2*h+2+2 = 2*h+4 := by omega
    rw [he] at hp
    exact h2.trans hp
  have h1 := core_opposite_last A h (2*h+4) b (!b) hpos (by omega) (by omega)
  have ha := A.cap_add
    (n := 2*h+4)
    (p := fun s => prefixClass A h h b (!b) s ∧ A.F s (2*(h+1)) b)
    (q := fun s => prefixClass A h h b (!b) s ∧ A.F s (2*(h+1)) (!b))
    (z := prefixClass A h h b (!b))
    (by intro s hs; exact hs.1)
    (by intro s hs; exact hs.1)
    (by intro s t hs ht; exact ⟨2*(h+1), by omega, b, hs.2, ht.2⟩)
  have hf := prefix_fill A h (2*h+4) b (!b) hpos (by omega) (by omega)
  omega

private theorem forced_prefix_split (h n : ℕ) (b : Bool) (hn : 0 < n) :
    A.cap n (prefixClass A h 1 b b) + A.cap n (prefixClass A h 1 b (!b)) ≤
      A.cap n (fun s => A.forced s ∧ A.F s (2*h) b) := by
  apply A.cap_add
    (by intro s hs; exact ⟨⟨b, hs.1⟩, hs.2.1⟩)
    (by intro s hs; exact ⟨⟨!b, hs.1⟩, hs.2.1⟩)
  intro s t hs ht
  exact ⟨0, hn, b, hs.1, ht.1⟩

private theorem odd_group (h : ℕ) (b : Bool) (hpos : 1 ≤ h)
    (hd : 2*h+2 ≤ A.D) (ht : A.turn b (2*h+1)) :
    2^(h+1)+1 ≤ A.cap (2*h+3) (fun s => A.forced s ∧ A.F s (2*h) b) := by
  have h1 := odd_row A h b hpos hd ht
  have h2 := core_baseline A h (2*h+3) b (!b) hpos (by omega) (by omega)
  have ha := forced_prefix_split A h (2*h+3) b (by omega)
  rw [pow_succ]
  omega

private theorem even_group (h : ℕ) (b : Bool) (hpos : 1 ≤ h)
    (hd : 2*h+3 ≤ A.D) (ht : A.turn b (2*h+1)) :
    2^(h+1)+3 ≤ A.cap (2*h+4) (fun s => A.forced s ∧ A.F s (2*h) b) := by
  have h1 := even_first_row A h b hpos hd ht
  have h2 := even_second_row A h b hpos hd ht
  have ha := forced_prefix_split A h (2*h+4) b (by omega)
  rw [pow_succ]
  omega

private theorem cap_forced_le (n : ℕ) (p : S → Prop) :
    A.cap n (fun s => A.forced s ∧ p s) ≤ A.P false n + A.P true n := by
  classical
  obtain ⟨u, hu, hcap⟩ := A.witness n (fun s => A.forced s ∧ p s)
  let uf := u.filter (A.front false)
  let ut := u.filter (fun s => ¬ A.front false s)
  have hfg : A.good n (A.front false) uf := by
    constructor
    · intro s hs; exact (mem_filter.mp hs).2
    · intro s hs t ht hne
      exact hu.2 s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 hne
  have htg : A.good n (A.front true) ut := by
    constructor
    · intro s hs
      have hmem := (mem_filter.mp hs).1
      have hnot := (mem_filter.mp hs).2
      obtain ⟨b, hb⟩ := (hu.1 s hmem).1
      cases b with
      | false => exact False.elim (hnot hb)
      | true => exact hb
    · intro s hs t ht hne
      exact hu.2 s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 hne
  have hcf := A.le_cap hfg
  have hct := A.le_cap htg
  have heq : uf.card + ut.card = u.card := card_filter_add_card_filter_not (A.front false)
  change uf.card ≤ A.P false n at hcf
  change ut.card ≤ A.P true n at hct
  omega

private theorem lift_group (n t u : ℕ) (b : Bool) (ht : 2*t+1 < n)
    (hd : n+2*u ≤ A.D+1) :
    2^u * A.cap n (fun s => A.forced s ∧ A.F s (2*t) b) ≤
      A.cap (n+2*u) (fun s => A.forced s ∧ A.F s (2*(t+u)) b) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hi := ih (by omega)
    have hdbl := A.cap_double (n := n+2*u)
      (p := fun s => A.forced s ∧ A.F s (2*(t+u)) b)
      (q := fun s => A.forced s ∧ A.F s (2*(t+(u+1))) b)
      (by omega) (by
        intro c s hs
        refine ⟨⟨c, A.pair c s⟩, ?_⟩
        have hf := A.shift (A.shift hs.2 (by omega) c) (by omega) c
        convert hf using 1)
    have he : n+2*u+2 = n+2*(u+1) := by omega
    rw [he] at hdbl
    rw [pow_succ]
    nlinarith

private theorem lift_front (n t : ℕ) (b c : Bool) (ht : 2*t+1 < n)
    (hd : n+2 ≤ A.D+1) :
    A.cap n (fun s => A.forced s ∧ A.F s (2*t) b) ≤
      A.cap (n+2) (fun s => A.front c s ∧ A.F s (2*(t+1)) b) := by
  apply A.cap_pair hd c
  intro s hs
  refine ⟨A.pair c s, ?_⟩
  have hf := A.shift (A.shift hs.2 (by omega) c) (by omega) c
  convert hf using 1

omit [Fintype S] in
private theorem first_odd_turn {b : Bool} {r m : ℕ} (hd : A.D = 2*m)
    (hf : A.First b r) (hq : r/2 < m) : A.turn b (2*(r/2)+1) := by
  have hlo := hf.lo
  have hr : r ≤ A.D := by omega
  have ht := hf.yes hr
  by_cases hpar : r % 2 = 0
  · have heq : r = 2*(r/2) := by omega
    have hl : r < A.D := by omega
    have hs := A.turn_succ ht (by omega) hl
    convert hs using 1; omega
  · have heq : r = 2*(r/2)+1 := by omega
    convert ht using 1; omega

private theorem even_group_baseline (m : ℕ) (b : Bool) (hm : 2 ≤ m) (hd : A.D = 2*m) :
    2^(m-1) ≤ A.cap (2*m) (fun s => A.forced s ∧ A.F s (2*(m-2)) b) := by
  by_cases hm2 : m = 2
  · subst m
    have hp := A.P_base b 4 (by omega) (by omega)
    have hh : A.P b 4 ≤ A.cap 4 (fun s => A.forced s ∧ A.F s 0 b) :=
      A.cap_mono (by intro s hs; exact ⟨⟨b, hs⟩, hs⟩)
    simpa using hp.trans hh
  · have hpos : 1 ≤ m-2 := by omega
    have h1 := core_baseline A (m-2) (2*m) b b hpos (by omega) (by omega)
    have h2 := core_baseline A (m-2) (2*m) b (!b) hpos (by omega) (by omega)
    have ha := forced_prefix_split A (m-2) (2*m) b (by omega)
    have he : m-1 = m-2+1 := by omega
    rw [he, pow_succ]
    omega

private theorem odd_group_baseline (m : ℕ) (b c : Bool) (hm : 3 ≤ m) (hd : A.D = 2*m) :
    2^(m-2) ≤ A.cap (2*m-1) (fun s => A.front c s ∧ A.F s (2*(m-2)) b) := by
  have hpos : 1 ≤ m-2 := by omega
  have h := core_baseline A (m-2) (2*m-1) b c hpos (by omega) (by omega)
  exact h.trans (A.cap_mono (by intro s hs; exact ⟨hs.1, hs.2.1⟩))

/-- The boundary replacement also covers the case where the marked digit is first. -/
private theorem q1_group (m : ℕ) (b : Bool) (hm : 2 ≤ m) (hd : A.D = 2*m)
    (ht : A.turn b (2*m-1)) :
    2^(m-1)+1 ≤ A.cap (2*m) (fun s => A.forced s ∧ A.F s (2*(m-2)) b) := by
  by_cases hm2 : m = 2
  · subst m
    have hl := turn_ladder A b 3 0 (by omega) (by omega) (by simpa using ht)
    have h2 : 2 ≤ A.cap 4 (fun s => A.run s b 0 3) := by simpa using hl
    obtain ⟨t, hconst⟩ := A.constant (!b)
    let s := A.push b (A.push b t)
    have hs0 : A.F s 0 b := A.pair b t
    have hs2 : A.F s 2 (!b) := by
      have hv := A.shift (A.shift (hconst 0 (by omega)) (by omega) b) (by omega) b
      simpa [s] using hv
    have h1 : 1 ≤ A.cap 4 (fun s => A.front b s ∧ A.F s 2 (!b)) := A.cap_one ⟨s, hs0, hs2⟩
    have ha := A.cap_add (n := 4) (p := fun s => A.run s b 0 3)
      (q := fun s => A.front b s ∧ A.F s 2 (!b))
      (z := fun s => A.forced s ∧ A.F s 0 b)
      (by intro s hs; exact ⟨⟨b, hs 0 (by omega) (by omega)⟩, hs 0 (by omega) (by omega)⟩)
      (by intro s hs; exact ⟨⟨b, hs.1⟩, hs.1⟩)
      (by intro s t hs ht; exact ⟨2, by omega, b, hs 2 (by omega) (by omega), ht.2⟩)
    simpa using (show 3 ≤ A.cap 4 (fun s => A.forced s ∧ A.F s 0 b) by omega)
  · have hpos : 1 ≤ m-2 := by omega
    have hl := turn_ladder A b (2*m-1) 0 (by omega) (by omega) ht
    have h2 : 2 ≤ A.cap (2*m) (fun s => A.run s b 0 (2*m-1)) := by
      have he : 2*m-1+0+1 = 2*m := by omega
      simpa [he] using hl
    have hmap : ∀ s, A.run s b 0 (2*m-1) →
        prefixClass A (m-2) (m-2) b b s ∧ A.F s (2*((m-2)+1)) b := by
      intro s hs
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · exact hs 0 (by omega) (by omega)
      · exact hs (2*(m-2)) (by omega) (by omega)
      · intro k _ hk; exact hs (2*k) (by omega) (by omega)
      · exact hs (2*((m-2)+1)) (by omega) (by omega)
    have h2' := h2.trans (A.cap_mono hmap)
    have h1 := core_opposite_last A (m-2) (2*m) b b hpos (by omega) (by omega)
    have ha := A.cap_add (n := 2*m)
      (p := fun s => prefixClass A (m-2) (m-2) b b s ∧ A.F s (2*((m-2)+1)) b)
      (q := fun s => prefixClass A (m-2) (m-2) b b s ∧ A.F s (2*((m-2)+1)) (!b))
      (z := prefixClass A (m-2) (m-2) b b)
      (by intro s hs; exact hs.1) (by intro s hs; exact hs.1)
      (by intro s t hs ht; exact ⟨2*((m-2)+1), by omega, b, hs.2, ht.2⟩)
    have hf := prefix_fill A (m-2) (2*m) b b hpos (by omega) (by omega)
    have hb := core_baseline A (m-2) (2*m) b (!b) hpos (by omega) (by omega)
    have hz := forced_prefix_split A (m-2) (2*m) b (by omega)
    have he : m-1 = m-2+1 := by omega
    rw [he, pow_succ]
    omega

private theorem even_group_gain (m h : ℕ) (b : Bool) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hq : h+2 ≤ m) (hd : A.D = 2*m) (ht : A.turn b (2*h+1)) :
    2^(m-1) + 3*2^(m-h-2) ≤
      A.cap (2*m) (fun s => A.forced s ∧ A.F s (2*(m-2)) b) := by
  have hb := even_group A h b hh (by omega) ht
  have hl := lift_group A (2*h+4) h (m-h-2) b (by omega) (by omega)
  have hen : 2*h+4 + 2*(m-h-2) = 2*m := by omega
  have het : h+(m-h-2) = m-2 := by omega
  rw [hen, het] at hl
  have hg := (Nat.mul_le_mul_left (2^(m-h-2)) hb).trans hl
  have hp : 2^(m-h-2) * 2^(h+1) = 2^(m-1) := by
    rw [← pow_add]
    congr 1
    omega
  nlinarith

private theorem odd_group_gain (m h : ℕ) (b c : Bool) (hm : 3 ≤ m) (hh : 1 ≤ h)
    (hq : h+3 ≤ m) (hd : A.D = 2*m) (ht : A.turn b (2*h+1)) :
    2^(m-2) + 2^(m-h-3) ≤
      A.cap (2*m-1) (fun s => A.front c s ∧ A.F s (2*(m-2)) b) := by
  have hb := odd_group A h b hh (by omega) ht
  have hl := lift_group A (2*h+3) h (m-h-3) b (by omega) (by omega)
  have hg := (Nat.mul_le_mul_left (2^(m-h-3)) hb).trans hl
  have hf := lift_front A (2*h+3 + 2*(m-h-3)) (h+(m-h-3)) b c (by omega) (by omega)
  have hf' := hg.trans hf
  have hen : 2*h+3 + 2*(m-h-3) + 2 = 2*m-1 := by omega
  have het : h+(m-h-3)+1 = m-2 := by omega
  rw [hen, het] at hf'
  have hp : 2^(m-h-3) * 2^(h+1) = 2^(m-2) := by
    rw [← pow_add]
    congr 1
    omega
  nlinarith

/-- The two gains supplied by the even and odd projection rows. -/
private def evenGain (q : ℕ) : ℕ := if q = 0 then 0 else if q = 1 then 1 else 3*2^(q-2)
private def oddGain (q : ℕ) : ℕ := if q < 3 then 0 else 2^(q-3)

private theorem gain_coverage (q : ℕ) : 2^q ≤ evenGain q + 2*oddGain q + 1 := by
  by_cases h0 : q = 0
  · simp [h0, evenGain, oddGain]
  by_cases h1 : q = 1
  · simp [h1, evenGain, oddGain]
  by_cases h2 : q = 2
  · simp [h2, evenGain, oddGain]
  have hq : 3 ≤ q := by omega
  have ha : q-2 = (q-3)+1 := by omega
  have hb : q = (q-3)+3 := by omega
  simp only [evenGain, oddGain, h0, h1, show ¬ q < 3 by omega, ↓reduceIte]
  rw [ha, hb, pow_succ, pow_add]
  norm_num
  omega

private theorem even_projection (m r : ℕ) (b : Bool) (hm : 2 ≤ m) (hd : A.D = 2*m)
    (hf : A.First b r) :
    2^(m-1) + evenGain (m-r/2) ≤
      A.cap (2*m) (fun s => A.forced s ∧ A.F s (2*(m-2)) b) := by
  have hlo := hf.lo
  have hh : 1 ≤ r/2 := by omega
  by_cases hzero : m-r/2 = 0
  · simpa [evenGain, hzero] using even_group_baseline A m b hm hd
  by_cases hone : m-r/2 = 1
  · have ht := first_odd_turn A hd hf (by omega)
    have he : 2*(r/2)+1 = 2*m-1 := by omega
    rw [he] at ht
    simpa [evenGain, hzero, hone] using q1_group A m b hm hd ht
  · have hq : r/2+2 ≤ m := by omega
    have ht := first_odd_turn A hd hf (by omega)
    have hg := even_group_gain A m (r/2) b hm hh hq hd ht
    have he : m-r/2-2 = m-(r/2)-2 := rfl
    simpa [evenGain, hzero, hone, he] using hg

private theorem odd_projection (m r : ℕ) (b c : Bool) (hm : 3 ≤ m) (hd : A.D = 2*m)
    (hf : A.First b r) :
    2^(m-2) + oddGain (m-r/2) ≤
      A.cap (2*m-1) (fun s => A.front c s ∧ A.F s (2*(m-2)) b) := by
  by_cases hs : m-r/2 < 3
  · simpa [oddGain, hs] using odd_group_baseline A m b c hm hd
  · have hlo := hf.lo
    have hh : 1 ≤ r/2 := by omega
    have hq : r/2+3 ≤ m := by omega
    have ht := first_odd_turn A hd hf (by omega)
    have hg := odd_group_gain A m (r/2) b c hm hh hq hd ht
    simpa [oddGain, hs] using hg

private theorem even_total (m i j : ℕ) (hm : 2 ≤ m) (hd : A.D = 2*m)
    (hi : A.First false i) (hj : A.First true j) :
    2^m + evenGain (m-i/2) + evenGain (m-j/2) ≤ A.P false (2*m) + A.P true (2*m) := by
  have h0 := even_projection A m i false hm hd hi
  have h1 := even_projection A m j true hm hd hj
  have ha := A.cap_add (n := 2*m)
    (p := fun s => A.forced s ∧ A.F s (2*(m-2)) false)
    (q := fun s => A.forced s ∧ A.F s (2*(m-2)) true)
    (z := fun s => A.forced s ∧ True)
    (by intro s hs; exact ⟨hs.1, trivial⟩)
    (by intro s hs; exact ⟨hs.1, trivial⟩)
    (by intro s t hs ht; exact ⟨2*(m-2), by omega, false, hs.2, ht.2⟩)
  have hb := cap_forced_le A (2*m) (fun _ => True)
  have hp : 2^m = 2*2^(m-1) := by
    have he : m-1+1 = m := by omega
    calc
      2^m = 2^(m-1+1) := by rw [he]
      _ = 2*2^(m-1) := by rw [pow_succ]; omega
  omega

private theorem odd_total (m i j : ℕ) (c : Bool) (hm : 2 ≤ m) (hd : A.D = 2*m)
    (hi : A.First false i) (hj : A.First true j) :
    2^(m-1) + oddGain (m-i/2) + oddGain (m-j/2) ≤ A.P c (2*m-1) := by
  by_cases hsmall : m = 2
  · subst m
    have hp := A.P_base c 3 (by omega) (by omega)
    have hgi : oddGain (2-i/2) = 0 := by simp [oddGain, show 2-i/2 < 3 by omega]
    have hgj : oddGain (2-j/2) = 0 := by simp [oddGain, show 2-j/2 < 3 by omega]
    simpa [hgi, hgj] using hp
  · have hm3 : 3 ≤ m := by omega
    have h0 := odd_projection A m i false c hm3 hd hi
    have h1 := odd_projection A m j true c hm3 hd hj
    have ha := A.cap_add (n := 2*m-1)
      (p := fun s => A.front c s ∧ A.F s (2*(m-2)) false)
      (q := fun s => A.front c s ∧ A.F s (2*(m-2)) true)
      (z := A.front c)
      (by intro s hs; exact hs.1)
      (by intro s hs; exact hs.1)
      (by intro s t hs ht; exact ⟨2*(m-2), by omega, false, hs.2, ht.2⟩)
    change _ ≤ A.P c (2*m-1) at ha
    have hp : 2^(m-1) = 2*2^(m-2) := by
      have he : m-1 = m-2+1 := by omega
      rw [he, pow_succ]
      omega
    omega

/-- Simultaneous projection improvements for the two first-turn seeds. -/
theorem bonus {m i j : ℕ} (hd : A.D = 2*m) (hm : 2 ≤ m)
    (hi : A.First false i) (hj : A.First true j) (c d : Bool) :
    2*2^m + 2^(m-i/2) + 2^(m-j/2) ≤
      A.P false (2*m) + A.P true (2*m) + A.P c (2*m-1) + A.P d (2*m-1) + 2 := by
  have he := even_total A m i j hm hd hi hj
  have hc := odd_total A m i j c hm hd hi hj
  have hd' := odd_total A m i j d hm hd hi hj
  have hg0 := gain_coverage (m-i/2)
  have hg1 := gain_coverage (m-j/2)
  have hp : 2^m = 2*2^(m-1) := by
    have heq : m-1+1 = m := by omega
    calc
      2^m = 2^(m-1+1) := by rw [heq]
      _ = 2*2^(m-1) := by rw [pow_succ]; omega
  omega

end
end TaskMemManuscript.Pair.System
