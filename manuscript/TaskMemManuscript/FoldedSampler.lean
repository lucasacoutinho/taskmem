import TaskMemManuscript.TwoGeneratorCapacity
import TaskMemManuscript.SixStateMinimum

/-!
A reduction that works for any stride, any horizon, and a fixed encoder.
Inside the stated error band, feasibility is equivalent to choosing a Boolean
label seen among the L most recent inputs at the requested time. Missing
pre-start inputs are zero. Thus a finite machine can be checked by tracking a
padded suffix of length D + L and which requested ages currently exist.
-/
namespace TaskMemManuscript.TagBand
open CausalMemory.Binary

def Seen (b : Bool) : ℕ → List Bool → Prop
  | 0, _ => False
  | n+1, h => h.headD false = b ∨ Seen b n h.tail

noncomputable def mass (r : ℝ) (b : Bool) (h : List Bool) : ℝ :=
  if b then value r h else 1 - value r h

variable {r ε : ℝ}

theorem mass_step (r : ℝ) (b : Bool) (h : List Bool) :
    mass r b h = r * mass r b h.tail + (if h.headD false = b then 1-r else 0) := by
  cases h with
  | nil => cases b <;> simp [mass, value]
  | cons a h => cases a <;> cases b <;> simp [mass, value] <;> ring

theorem unit_mass (hr : 0 ≤ r) (hr1 : r ≤ 1) (b : Bool) (h : List Bool) :
    0 ≤ mass r b h ∧ mass r b h ≤ 1 := by
  have hlo := value_nonneg hr hr1 h
  have hhi := value_le_one hr hr1 h
  cases b <;> simp only [mass, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

theorem seen_lower (hr : 0 ≤ r) (hr1 : r ≤ 1) (b : Bool) (n : ℕ) (h : List Bool)
    (p : Seen b (n+1) h) : (1-r)*r^n ≤ mass r b h := by
  rw [mass_step]
  induction n generalizing h with
  | zero =>
    have e : h.headD false = b := by simpa [Seen] using p
    rw [ite_eq_left e, pow_zero, mul_one]
    linarith [mul_nonneg hr (unit_mass hr hr1 b h.tail).1]
  | succ n ih =>
    rcases p with e | p
    · rw [ite_eq_left e]
      have hn := mul_nonneg hr (unit_mass hr hr1 b h.tail).1
      have hpow := pow_le_one₀ hr hr1 (n := n+1)
      nlinarith [mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hr1)]
    · have prev := ih h.tail p
      rw [← mass_step] at prev
      rw [pow_succ]
      split <;> nlinarith [mul_le_mul_of_nonneg_left prev hr]

theorem unseen_upper (hr : 0 ≤ r) (hr1 : r ≤ 1) (b : Bool) (n : ℕ) (h : List Bool)
    (p : ¬ Seen b n h) : mass r b h ≤ r^n := by
  induction n generalizing h with
  | zero => simpa using (unit_mass hr hr1 b h).2
  | succ n ih =>
    have e : h.headD false ≠ b := fun eq => p (Or.inl eq)
    have tail : ¬ Seen b n h.tail := fun u => p (Or.inr u)
    rw [mass_step, ite_eq_right e, add_zero, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih h.tail tail) hr

def Labels {M : Type*} (L D : ℕ) (encode : List Bool → M) (tag : M → ℕ → Bool) : Prop :=
  ∀ h j, j ≤ D → j ≤ h.length → Seen (tag (encode h) j) L (h.drop j)

theorem decode_accurate {M : Type*} {encode : List Bool → M} {D n : ℕ} {tag : M → ℕ → Bool}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (low : 1-(1-r)*r^n ≤ 2*ε)
    (good : Labels (n+1) D encode tag) :
    Accurate r ε D encode (fun s j => if tag s j then 1-ε else ε) := by
  intro h j hj ht
  have big := seen_lower hr hr1 _ n _ (good h j hj ht)
  have hlo := value_nonneg hr hr1 (h.drop j)
  have hhi := value_le_one hr hr1 (h.drop j)
  apply abs_le.mpr
  cases e : tag (encode h) j <;> simp [mass, e] at big ⊢ <;> constructor <;> linarith

theorem of_labels {M : Type*} {encode : List Bool → M} {D n : ℕ} {tag : M → ℕ → Bool}
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (low : 1-(1-r)*r^n ≤ 2*ε)
    (good : Labels (n+1) D encode tag) : ∃ read, Accurate r ε D encode read :=
  ⟨_, decode_accurate hr hr1 low good⟩

theorem labels_of_accurate {M : Type*} {encode : List Bool → M} {read : M → ℕ → ℝ}
    {D L : ℕ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (high : 2*ε < 1-2*r^L)
    (acc : Accurate r ε D encode read) : ∃ tag, Labels L D encode tag := by
  classical
  refine ⟨fun s j => decide (1/2 < read s j), ?_⟩
  intro h j hj ht
  obtain ⟨ha, hb⟩ := abs_le.mp (acc h j hj ht)
  by_contra bad
  have small := unseen_upper hr hr1 _ _ _ bad
  simp only [mass, decide_eq_true_eq] at small
  split at small <;> linarith

theorem feasible_iff {M : Type*} (encode : List Bool → M) (D n : ℕ)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (low : 1-(1-r)*r^n ≤ 2*ε)
    (high : 2*ε < 1-2*r^(n+1)) :
    (∃ read, Accurate r ε D encode read) ↔ ∃ tag, Labels (n+1) D encode tag := by
  constructor
  · rintro ⟨read, acc⟩
    exact labels_of_accurate hr hr1 high acc
  · rintro ⟨tag, good⟩
    exact of_labels hr hr1 low good

#print axioms feasible_iff

theorem forced_bit {b c : Bool} {n k : ℕ} {tail : List Bool}
    (hk : n ≤ k) (seen : Seen b n (List.replicate k c ++ tail)) : b = c := by
  induction n generalizing k with
  | zero => exact False.elim seen
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [List.replicate_succ, List.cons_append] at seen
      rcases seen with h | h
      · exact h.symm
      · exact ih (by omega : n ≤ k) h

/-- Along a fixed input, a repeated state recurs arbitrarily late. -/
theorem recur_late {M : Type*} (f : ℕ → M) (step : M → M)
    (succ : ∀ i, f (i+1) = step (f i)) (i j : ℕ) (lt : i < j) (eq : f i = f j)
    (k : ℕ) : ∃ t, k ≤ t ∧ f t = f i := by
  have slide (u : ℕ) : f (i+u) = f (j+u) := by
    induction u with
    | zero => exact eq
    | succ u ih => rw [← Nat.add_assoc, ← Nat.add_assoc, succ, succ (j+u), ih]
  induction k with
  | zero => exact ⟨i, Nat.zero_le _, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht, same⟩ := ih
    by_cases hi : t < i
    · exact ⟨i, by omega, rfl⟩
    · refine ⟨j+(t-i), by omega, ?_⟩
      rw [← slide, Nat.add_sub_of_le (by omega : i ≤ t), same]

/-- The age-D label separates the two directions of a step response. Each
direction has D+1 distinct states before it can settle at its new value. -/
theorem delay_lower {M : Type*} [Fintype M] {D : ℕ}
    (hr : 0 ≤ r) (hr1 : r < 1) (he : 2*ε < 1)
    (initial : M) (push : Bool → M → M) (read : M → ℕ → ℝ)
    (good : Accurate r ε D (List.foldr push initial) read) :
    2*(D+1) ≤ Fintype.card M := by
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (show 0 < (1-2*ε)/2 by linarith) hr1
  obtain ⟨tag, ok⟩ := labels_of_accurate hr hr1.le (L := L) (by linarith) good
  let history (b : Bool) (i : ℕ) := List.replicate i (!b) ++ List.replicate (D+L) b
  let path (b : Bool) (i : ℕ) := (history b i).foldr push initial
  have seen (b : Bool) (i : ℕ) : Seen (tag (path b i) D) L ((history b i).drop D) :=
    ok _ _ le_rfl (by simp [history]; omega)
  have early (b : Bool) (i : ℕ) (hi : i ≤ D) : tag (path b i) D = b := by
    have p := seen b i
    simp only [history, List.drop_append, List.drop_replicate, List.length_replicate,
      Nat.sub_eq_zero_of_le hi, List.replicate_zero, List.nil_append] at p
    apply forced_bit (k := D+L-(D-i)) (tail := []) (by omega : L ≤ D+L-(D-i))
    simpa only [List.append_nil] using p
  have late (b : Bool) (i : ℕ) (hi : D+L ≤ i) : tag (path b i) D = !b := by
    have p := seen b i
    unfold history at p
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate] at p
    exact forced_bit (by omega : L ≤ i-D) p
  have distinct (b : Bool) (i j : Fin (D+1)) (lt : i.val < j.val)
      (eq : path b i.val = path b j.val) : False := by
    have step (u : ℕ) : path b (u+1) = push (!b) (path b u) := by
      simp [path, history, List.replicate_succ]
    obtain ⟨t, ht, same⟩ := recur_late (path b) (push (!b)) step _ _ lt eq (D+L)
    have h := late b t ht
    rw [same, early b _ (by omega)] at h
    cases b <;> contradiction
  let code (x : Bool × Fin (D+1)) := path x.1 x.2.val
  have inj : Function.Injective code := by
    rintro ⟨a,i⟩ ⟨b,j⟩ eq
    change path a i.val = path b j.val at eq
    have ab := congrArg (fun u => tag u D) eq
    rw [early a _ (by omega), early b _ (by omega)] at ab
    subst b
    rcases lt_trichotomy i.val j.val with lt | e | gt
    · exact (distinct a i j lt eq).elim
    · rw [Fin.ext e]
    · exact (distinct a j i gt eq.symm).elim
  simpa using Fintype.card_le_of_injective code inj

#print axioms delay_lower

end TaskMemManuscript.TagBand

/-! Store one of two constant words, or a nonconstant word with a countdown.
When the word becomes constant we can sample again immediately. -/
namespace TaskMemManuscript.FoldedSampler
open CausalMemory.Binary TagBand

variable {m n : ℕ}

def Uniform (w : Bits (m+1)) : Prop := ∀ i, w i = w 0

instance (w : Bits (m+1)) : Decidable (Uniform w) := by
  unfold Uniform
  infer_instance

abbrev State (m n : ℕ) := Bool ⊕ (Fin (n+1) × {w : Bits (m+1) // ¬ Uniform w})

theorem state_count (m n : ℕ) :
    Fintype.card (State m n) = 2 + (n+1) * (2^(m+1) - 2) := by
  let e : {w : Bits (m+1) // Uniform w} ≃ Bool :=
    { toFun := fun w => w.val 0
      invFun := fun b => ⟨fun _ => b, fun _ => rfl⟩
      left_inv := fun w => Subtype.ext (funext fun i => (w.property i).symm)
      right_inv := fun _ => rfl }
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_congr e]
  simp [Bits]

def pack (q : Fin (n+1)) (w : Bits (m+1)) : State m n :=
  if u : Uniform w then .inl (w 0) else .inr (q, ⟨w,u⟩)

def word : State m n → Bits (m+1)
  | .inl b => fun _ => b
  | .inr p => p.2.val

def waitSteps : State m n → ℕ
  | .inl _ => 0
  | .inr p => p.1.val

theorem wait_le (s : State m n) : waitSteps s ≤ n := by
  cases s with
  | inl => exact Nat.zero_le _
  | inr p => exact Nat.le_of_lt_succ p.1.isLt

theorem wait_pack (q : Fin (n+1)) (w : Bits (m+1)) :
    waitSteps (pack q w) ≤ q.val := by
  unfold pack
  split <;> simp [waitSteps]

theorem word_pack (q : Fin (n+1)) (w : Bits (m+1)) : word (pack q w) = w := by
  unfold pack
  split
  · rename_i u
    exact funext fun i => (u i).symm
  · rfl

def atAge (w : Bits (m+1)) (n q j : ℕ) : Bool :=
  w ⟨min ((j+q)/(n+1)) m, by omega⟩

def label (s : State m n) (j : ℕ) := atAge (word s) n (waitSteps s) j

theorem label_pack (q : Fin (n+1)) (w : Bits (m+1)) (j : ℕ) :
    label (pack q w) j = atAge w n q.val j := by
  unfold label
  rw [word_pack]
  unfold pack
  split
  · rename_i u
    unfold atAge
    exact (u _).trans (u _).symm
  · rfl

def push (b : Bool) (s : State m n) : State m n :=
  if waitSteps s = 0 then pack (Fin.last n) (shift b (word s))
  else pack ⟨waitSteps s - 1, by have := wait_le s; omega⟩ (word s)

theorem shift_label (b : Bool) (s : State m n) (j : ℕ) (hj : j < m*(n+1)) :
    label (push b s) (j+1) = label s j := by
  unfold push
  split
  · rename_i h
    rw [label_pack]
    have hdiv : j / (n+1) < m := (Nat.div_lt_iff_lt_mul (by omega)).2 hj
    have hadd : (j+1+n)/(n+1) = j/(n+1)+1 := by
      rw [show j+1+n = j+(n+1) by omega, Nat.add_div_right _ (by omega)]
    simp [label, atAge, h, shift, hadd, Nat.min_eq_left (show j/(n+1)+1 ≤ m by omega),
      Nat.min_eq_left hdiv.le]
  · rename_i h
    rw [label_pack]
    simp only [label, atAge, show j+1+(waitSteps s-1) = j+waitSteps s by omega]

theorem seen_mono {k l : ℕ} {h : List Bool} {b : Bool} (p : Seen b k h) (e : k ≤ l) :
    Seen b l h := by
  induction k generalizing h l with
  | zero => exact False.elim p
  | succ k ih =>
    cases l with
    | zero => omega
    | succ l =>
      rcases p with u | v
      · exact Or.inl u
      · exact Or.inr (ih v (by omega))

def run (m n : ℕ) (h : List Bool) : State m n := h.foldr push (.inl false)

theorem current (m n : ℕ) (h : List Bool) :
    Seen (word (run m n h) 0) (n+1-waitSteps (run m n h)) h := by
  induction h with
  | nil => exact Or.inl rfl
  | cons b h ih =>
    let s := run m n h
    change Seen (word (push b s) 0) (n+1-waitSteps (push b s)) (b::h)
    have hb := wait_le s
    unfold push
    split
    · rw [word_pack]
      apply seen_mono (k := 1)
      · exact Or.inl (by simp [shift])
      · have hp := wait_pack (Fin.last n) (shift b (word s))
        simp only [Fin.val_last] at hp
        omega
    · rename_i hu
      rw [word_pack]
      apply seen_mono (k := n+1-waitSteps s+1)
      · exact Or.inr ih
      · have hp := wait_pack (n := n) ⟨waitSteps s - 1, by omega⟩ (word s)
        dsimp only at hp
        omega

theorem valid (m n : ℕ) : Labels (n+1) (m*(n+1)) (run m n) label := by
  intro h j hj ht
  induction j generalizing h with
  | zero =>
    have eq : label (run m n h) 0 = word (run m n h) 0 := by
      simp [label, atAge, Nat.div_eq_of_lt (Nat.lt_succ_of_le (wait_le (run m n h)))]
    rw [eq, List.drop_zero]
    exact seen_mono (current m n h) (Nat.sub_le _ _)
  | succ j ih =>
    cases h with
    | nil => simp at ht
    | cons b h =>
      change Seen (label (push b (run m n h)) (j+1)) (n+1) (h.drop j)
      rw [shift_label b _ j hj]
      exact ih h (by omega) (by simpa using ht)

theorem upper (m n : ℕ) {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (low : 1-(1-r)*r^n ≤ 2*ε) :
    ∃ read, Accurate r ε (m*(n+1)) (run m n) read :=
  of_labels hr hr1 low (valid m n)

#print axioms state_count
#print axioms upper
end TaskMemManuscript.FoldedSampler

namespace TaskMemManuscript.TagBand
open CausalMemory.Binary TaskMemManuscript.TwoGeneratorCapacity

def HasMachine (r ε : ℝ) (D K : ℕ) : Prop :=
  ∃ (initial : Fin K) (step : Bool → Fin K → Fin K) (read : Fin K → ℕ → ℝ),
    Accurate r ε D (List.foldr step initial) read

variable {r ε : ℝ}

theorem folded_witness (m n : ℕ) {K : ℕ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (low : 1-(1-r)*r^n ≤ 2*ε) (size : 2 + (n+1)*(2^(m+1)-2) = K) :
    HasMachine r ε (m*(n+1)) K := by
  let e := Fintype.equivFinOfCardEq (α := FoldedSampler.State m n)
    (show Fintype.card (FoldedSampler.State m n) = K by rw [FoldedSampler.state_count, size])
  obtain ⟨out, acc⟩ := FoldedSampler.upper m n hr hr1 low
  let step (b : Bool) (s : Fin K) := e (FoldedSampler.push b (e.symm s))
  refine ⟨e (.inl false), step, fun s => out (e.symm s), ?_⟩
  intro h j hj ht
  have eq : e.symm (h.foldr step (e (.inl false))) = FoldedSampler.run m n h := by
    clear ht
    induction h with
    | nil => simp [FoldedSampler.run]
    | cons b h ih =>
      simp only [List.foldr_cons, step, Equiv.symm_apply_apply]
      exact congrArg (FoldedSampler.push b) ih
  dsimp only
  rw [eq]
  exact acc h j hj ht

theorem exact_coarse (n : ℕ) (hr : 0 ≤ r) (hr1 : r < 1)
    (low : 1-(1-r)*r^n ≤ 2*ε) (high : 2*ε < 1) :
    HasMachine r ε (n+1) (2*(n+2)) ∧
      ∀ K, HasMachine r ε (n+1) K → 2*(n+2) ≤ K := by
  constructor
  · simpa using folded_witness 1 n hr hr1.le low (K := 2*(n+2)) (by norm_num; omega)
  · rintro K ⟨init, step, dec, good⟩
    simpa using delay_lower hr hr1 high init step dec good

#print axioms exact_coarse

theorem exact_two (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (low : 1-(1-r)*r ≤ 2*ε) (high : 2*ε < 1-2*r^2) :
    HasMachine r ε 2 6 ∧ ∀ K, HasMachine r ε 2 K → 6 ≤ K := by
  constructor
  · obtain ⟨init, step, dec, good, _⟩ :=
      TaskMemManuscript.SixStateMinimum.six_state_witness
    refine ⟨init, step, ?_⟩
    apply (feasible_iff _ 2 1 hr hr1 (by simpa using low) high).mpr
    exact (feasible_iff _ 2 1 (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)
      (ε := 13/32) (by norm_num) (by norm_num)).mp ⟨dec, good⟩
  · rintro K ⟨init, step, dec, good⟩
    have bound := accurate_two_generator_lower 2 (by decide) hr hr1 high init step dec good
    norm_num at bound
    exact bound

theorem bounds_eight (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (low : 1-(1-r)*r ≤ 2*ε) (high : 2*ε < 1-2*r^2) :
    HasMachine r ε 8 62 ∧ ∀ K, HasMachine r ε 8 K → 34 ≤ K := by
  constructor
  · exact folded_witness 4 1 hr hr1 (by simpa using low) (by decide)
  · rintro K ⟨init, step, dec, good⟩
    have bound := accurate_two_generator_lower 5 (by decide) hr hr1 high init step dec good
    norm_num at bound
    exact bound

#print axioms exact_two
#print axioms bounds_eight
end TaskMemManuscript.TagBand
