import TaskMemManuscript.FoldedSampler

/-!
The public register carries a dense integer between calls. During a batch the
kernel instead keeps a little-endian sample word and a countdown. Here m+1 is
the number of samples, n+1 the stride and m*(n+1) the horizon.
-/

namespace TaskMemManuscript.FoldedPacking
open CausalMemory.Binary FoldedSampler

variable {m n : ℕ}

abbrev View (m : ℕ) := Bits (m+1) × ℕ

def view (s : State m n) : View m := (word s, waitSteps s)

def number (w : Bits (m+1)) : ℕ := (BitVec.ofBoolListLE (List.ofFn w)).toNat

theorem number_lt (w : Bits (m+1)) : number w < 2^(m+1) := by
  simpa only [number, List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn w)).isLt

theorem bit_number (w : Bits (m+1)) (i : Fin (m+1)) :
    (number w).testBit i.val = w i := by
  change (BitVec.ofBoolListLE (List.ofFn w)).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt)]
  simp only [List.getElem_ofFn, Option.getD_some]

private theorem interior (w : Bits (m+1)) (h : ¬ Uniform w) :
    1 ≤ number w ∧ number w < 2^(m+1)-1 := by
  have small := number_lt w
  have nz : number w ≠ 0 := by
    intro z
    apply h
    intro i
    rw [← bit_number w i, ← bit_number w 0, z]
    simp
  have ne : number w ≠ 2^(m+1)-1 := by
    intro e
    apply h
    intro i
    rw [← bit_number w i, ← bit_number w 0, e]
    simp [i.isLt]
  omega

def count (m n : ℕ) := 2 + (n+1)*(2^(m+1)-2)

def save (n : ℕ) (v : View m) : ℕ :=
  if Uniform v.1 then (v.1 0).toNat
  else 2 + ((number v.1-1)*(n+1) + v.2)

def load (m n p : ℕ) : View m :=
  if p < 2 then (fun _ => p.testBit 0, 0)
  else (fun i => ((p-2)/(n+1)+1).testBit i.val, (p-2)%(n+1))

def payload (s : State m n) := save n (view s)

theorem load_payload (s : State m n) : load m n (payload s) = view s := by
  cases s with
  | inl b =>
    cases b <;> simp [payload, save, view, word, waitSteps, Uniform, load]
  | inr p =>
    obtain ⟨q,w,hw⟩ := p
    have hq := q.isLt
    have hw0 := (interior w hw).1
    change load m n (save n (w, q.val)) = (w, q.val)
    unfold save
    rw [ite_eq_right hw]
    change load m n (2 + ((number w-1)*(n+1) + q.val)) = _
    unfold load
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.add_comm _ q.val,
      Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt hq,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq, zero_add, Nat.sub_add_cancel hw0]
    exact Prod.ext (funext (bit_number w)) rfl

theorem payload_lt (s : State m n) : payload s < count m n := by
  unfold count payload save
  split
  · cases (view s).1 0 <;> simp
    omega
  · rename_i hw
    have bound := (interior (view s).1 hw).2
    have positive := (interior (view s).1 hw).1
    have h := Nat.mul_le_mul_right (n+1)
      (show number (view s).1-1+1 ≤ 2^(m+1)-2 by omega)
    rw [Nat.succ_mul] at h
    have hw' : (view s).2 ≤ n := wait_le s
    rw [Nat.mul_comm (n+1)]
    omega

theorem view_injective : Function.Injective (view (m := m) (n := n)) := by
  have restore (s : State m n) :
      pack (n := n) ⟨waitSteps s, Nat.lt_succ_of_le (wait_le s)⟩ (word s) = s := by
    cases s with
    | inl b => simp [word, pack, Uniform]; rfl
    | inr p => simp [word, waitSteps, pack, p.2.property]
  intro s t h
  have hw : word s = word t := congrArg Prod.fst h
  have hq : waitSteps s = waitSteps t := congrArg Prod.snd h
  have eq : (⟨waitSteps s, Nat.lt_succ_of_le (wait_le s)⟩ : Fin (n+1)) =
      ⟨waitSteps t, Nat.lt_succ_of_le (wait_le t)⟩ := Fin.ext hq
  exact (restore s).symm.trans (by rw [eq, hw, restore])

/-- Every accepted code represents exactly one abstract state. -/
theorem payload_bijective (m n : ℕ) :
    Function.Bijective (fun s : State m n => (⟨payload s, payload_lt s⟩ : Fin (count m n))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro s t e
    have eq : payload s = payload t := congrArg Fin.val e
    apply view_injective
    rw [← load_payload, eq, load_payload]
  · rw [state_count, Fintype.card_fin, count]

theorem save_load {p : ℕ} (h : p < count m n) : save n (load m n p) = p := by
  obtain ⟨s, hs⟩ := (payload_bijective m n).2 ⟨p,h⟩
  have eq : payload s = p := congrArg Fin.val hs
  rw [← eq, load_payload]
  rfl

/-- The Rust register updates its limbs in place. A nonzero countdown
leaves every bit unchanged, including the oldest retained bit. -/
def tick (n : ℕ) (v : View m) (b : Bool) : View m :=
  if v.2 = 0 then
    let w := shift b v.1
    (w, if Uniform w then 0 else n)
  else (v.1, v.2-1)

theorem view_pack (q : Fin (n+1)) (w : Bits (m+1)) :
    view (pack q w) = (w, if Uniform w then 0 else q.val) := by
  unfold view
  rw [word_pack]
  unfold pack
  split <;> simp_all [waitSteps]

theorem tick_view (s : State m n) (b : Bool) :
    tick n (view s) b = view (push b s) := by
  unfold tick view push
  by_cases h : waitSteps s = 0
  · simp only [h, ↓reduceIte]
    exact (view_pack (Fin.last n) (shift b (word s))).symm
  · have non : ¬ Uniform (word s) := by
      cases s with
      | inl => exact (h rfl).elim
      | inr p => exact p.2.property
    simp only [h, ↓reduceIte]
    exact (show view (pack (n := n) ⟨waitSteps s-1, by have := wait_le s; omega⟩ (word s)) = _
      from by rw [view_pack, ite_eq_right non]).symm

/-- Events arrive oldest first. The abstract histories in the paper are newest first. -/
def advance (m n p : ℕ) (events : List Bool) : ℕ :=
  save n (events.foldl (tick n) (load m n p))

theorem advance_payload (s : State m n) (events : List Bool) :
    advance m n (payload s) events = payload (events.foldl (fun t b => push b t) s) := by
  unfold advance
  rw [load_payload]
  induction events generalizing s with
  | nil => rfl
  | cons b events ih =>
    rw [List.foldl_cons, tick_view, List.foldl_cons, ih]

theorem advance_lt {p : ℕ} (hp : p < count m n) (events : List Bool) :
    advance m n p events < count m n := by
  obtain ⟨s,hs⟩ := (payload_bijective m n).2 ⟨p,hp⟩
  have eq : payload s = p := congrArg Fin.val hs
  rw [← eq, advance_payload]
  exact payload_lt _

theorem advance_append {p : ℕ} (hp : p < count m n) (a b : List Bool) :
    advance m n p (a ++ b) = advance m n (advance m n p a) b := by
  obtain ⟨s,hs⟩ := (payload_bijective m n).2 ⟨p,hp⟩
  have eq : payload s = p := congrArg Fin.val hs
  rw [← eq, advance_payload, advance_payload, advance_payload, List.foldl_append]

theorem advance_zero (m n : ℕ) (h : List Bool) :
    advance m n 0 h.reverse = payload (run m n h) := by
  have start : payload (m := m) (n := n) (.inl false) = 0 := by
    simp [payload, save, view, word, Uniform]
  nth_rw 1 [← start]
  rw [advance_payload, List.foldl_reverse]
  rfl

def tag (m n p j : ℕ) : Bool :=
  let v := load m n p
  (number v.1).testBit ((j+v.2)/(n+1))

theorem index_le (s : State m n) {j : ℕ} (hj : j ≤ m*(n+1)) :
    (j+waitSteps s)/(n+1) ≤ m := by
  have h := wait_le s
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos n), Nat.succ_mul]
  change j + waitSteps s < m*(n+1) + (n+1)
  omega

theorem tag_payload (s : State m n) {j : ℕ} (hj : j ≤ m*(n+1)) :
    tag m n (payload s) j = label s j := by
  simp only [tag, load_payload, view, label, atAge, Nat.min_eq_left (index_le s hj)]
  exact bit_number _ ⟨_, Nat.lt_succ_of_le (index_le s hj)⟩

/-- The packed decoder returns the two values used by the runtime.
This bound covers startup, arbitrary batch lengths and every valid age. -/
theorem packed_accurate (m n : ℕ) {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (low : 1-(1-r)*r^n ≤ 2*ε) :
    Accurate r ε (m*(n+1)) (fun h => advance m n 0 h.reverse)
      (fun p j => if tag m n p j then 1-ε else ε) := by
  apply TagBand.decode_accurate hr hr1 low
  intro h j hj ht
  dsimp only
  rw [advance_zero, tag_payload _ hj]
  exact valid m n h j hj ht

#print axioms payload_bijective
#print axioms advance_append
#print axioms packed_accurate

/-! The stride-two codec uses a one-bit shift instead of division by a
general stride. These are its input and output bit contracts. -/

theorem pair_count (m : ℕ) : count m 1 = 2^(m+2)-2 := by
  have h : 0 < (2:ℕ)^m := by positivity
  unfold count
  rw [pow_succ _ (m+1), pow_succ]
  omega

theorem pair_width (hm : 1 ≤ m) :
    2^(m+1) < count m 1 ∧ count m 1 ≤ 2^(m+2) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hm
  rw [pair_count, pow_succ _ (m+1), pow_succ]
  omega

private theorem shifted_constant {p : ℕ} (hp : p < 2^(m+2)) (b : Bool) :
    (∀ i : Fin (m+1), p.testBit (i.val+1) = b) ↔
      p / 2 = if b then 2^(m+1)-1 else 0 := by
  have h : p / 2 < 2^(m+1) := by rw [pow_succ _ (m+1)] at hp; omega
  constructor
  · intro bits
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < m+1
    · rw [← Nat.testBit_succ, bits ⟨i,hi⟩]
      cases b <;> simp [hi]
    · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m+1 ≤ i)))]
      cases b <;> simp [hi]
  · intro eq i
    rw [Nat.testBit_succ, eq]
    cases b <;> simp [i.isLt]

/-- An all-ones shifted word marks precisely the two rejected codes. -/
theorem pair_spare {p : ℕ} (hp : p < 2^(m+2)) :
    (∀ i : Fin (m+1), p.testBit (i.val+1) = true) ↔ count m 1 ≤ p := by
  rw [shifted_constant hp, pair_count, pow_succ _ (m+1)]
  rw [pow_succ _ (m+1)] at hp
  simp only [↓reduceIte]
  omega

theorem pair_decode {p : ℕ} (hp : p < count m 1) :
    load m 1 p = if ∀ i : Fin (m+1), p.testBit (i.val+1) = false then
      (fun _ => p.testBit 0, 0)
    else (fun i => p.testBit (i.val+1), (p.testBit 0).toNat) := by
  rw [pair_count] at hp
  have h := shifted_constant (m := m) (p := p) (by omega) false
  unfold load
  simp only [h, Bool.false_eq_true, ↓reduceIte]
  split
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]
    apply Prod.ext
    · funext i
      simp only [Nat.testBit_succ, show (p-2)/(1+1)+1 = p/2 by omega]
    · simp only [Nat.testBit_zero]
      by_cases bit : p % 2 = 1 <;> simp [bit] <;> omega

/-- Output contract of the stride-two limb encoder, expressed bit by bit. -/
def PairCode (v : View m) (p : ℕ) : Prop :=
  p.testBit 0 = (if Uniform v.1 then v.1 0 else decide (v.2 = 1)) ∧
  (∀ i : Fin (m+1), p.testBit (i.val+1) = if Uniform v.1 then false else v.1 i) ∧
  (∀ k ≥ m+2, p.testBit k = false)

theorem pair_encode (s : State m 1) : PairCode (view s) (payload s) := by
  unfold PairCode view
  dsimp only
  have h := payload_lt s
  rw [pair_count] at h
  refine ⟨?_, ?_, fun k hk => Nat.testBit_lt_two_pow
    (lt_of_lt_of_le (by omega : payload s < 2^(m+2)) (Nat.pow_le_pow_right (by decide) hk))⟩
  · have wait := wait_le s
    change (save 1 (word s, waitSteps s)).testBit 0 = _
    unfold save
    by_cases u : Uniform (word s)
    · rw [ite_eq_left u, ite_eq_left u]
      dsimp only
      cases word s 0 <;> rfl
    · rw [ite_eq_right u, ite_eq_right u, Nat.testBit_zero]
      simp only [decide_eq_decide]
      omega
  · intro i
    change (save 1 (word s, waitSteps s)).testBit (i.val+1) = _
    unfold save
    by_cases u : Uniform (word s)
    · rw [ite_eq_left u, ite_eq_left u, Nat.testBit_succ]
      dsimp only
      cases word s 0 <;> simp
    · have nz := (interior _ u).1
      have wait := wait_le s
      rw [ite_eq_right u, ite_eq_right u, Nat.testBit_succ]
      change ((2 + ((number (word s)-1)*(1+1) + waitSteps s))/2).testBit i.val = _
      rw [show (2 + ((number (word s)-1)*(1+1) + waitSteps s))/2 = number (word s) by omega]
      exact bit_number _ i

/-- The contract uniquely determines the integer, even when the limb array
has been padded with leading zeros. -/
theorem pair_code_iff (s : State m 1) (p : ℕ) : PairCode (view s) p ↔ p = payload s := by
  constructor
  · rintro ⟨low, bits, high⟩
    obtain ⟨low', bits', high'⟩ := pair_encode s
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => exact low.trans low'.symm
    | succ i =>
      by_cases h : i < m+1
      · exact (bits ⟨i,h⟩).trans (bits' ⟨i,h⟩).symm
      · exact (high _ (by omega)).trans (high' _ (by omega)).symm
  · rintro rfl
    exact pair_encode s

#print axioms pair_code_iff
#print axioms pair_decode
#print axioms pair_spare

end TaskMemManuscript.FoldedPacking
