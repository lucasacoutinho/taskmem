import Lean

namespace TaskMemBounded

/-- Zero encodes the empty list. The newest symbol occupies the low digit. -/
def wordRank (m : Nat) : List Nat → Nat
  | [] => 0
  | a :: h => (a + m * wordRank m h).succ

def decodeWord (m : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | _ + 1, 0 => []
  | n + 1, r + 1 => r % m :: decodeWord m n (r / m)

theorem decodeWord_rank (m fuel : Nat) (h : List Nat) (valid : ∀ a ∈ h, a < m) :
    decodeWord m fuel (wordRank m h) = h.take fuel := by
  induction fuel generalizing h with
  | zero => simp [decodeWord]
  | succ n ih =>
    cases h with
    | nil => simp [wordRank, decodeWord]
    | cons a h =>
      have ha : a < m := valid a (by simp)
      have hm : 0 < m := by omega
      have tail : ∀ b ∈ h, b < m := fun b hb => valid b (by simp [hb])
      simp [wordRank, decodeWord, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha,
        Nat.mod_eq_of_lt ha, ih h tail]

def wordPush (m : Nat) (width payload symbol : Nat) : Nat :=
  match width with
  | 0 => 0
  | n + 1 => (symbol + m * wordRank m (decodeWord m n payload)).succ

theorem wordPush_rank (m width symbol : Nat) (h : List Nat) (valid : ∀ a ∈ h, a < m) :
    wordPush m width (wordRank m h) symbol = wordRank m ((symbol :: h).take width) := by
  cases width with
  | zero => simp [wordPush, wordRank]
  | succ n => simp [wordPush, decodeWord_rank m n h valid, wordRank]

theorem folded_wordPush_rank (m width : Nat) (h : List Nat) (valid : ∀ a ∈ h, a < m) :
    h.foldr (fun a r => wordPush m width r a) 0 = wordRank m (h.take width) := by
  induction h with
  | nil => simp [wordRank]
  | cons a h ih =>
    have tail : ∀ b ∈ h, b < m := fun b hb => valid b (by simp [hb])
    have bounded : ∀ b ∈ h.take width, b < m := fun b hb => tail b (List.mem_of_mem_take hb)
    simp only [List.foldr_cons, ih tail, wordPush_rank m width a _ bounded]
    cases width with
    | zero => rfl
    | succ n => simp [List.take_take]

def wordStates (m : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => 1 + m * wordStates m n

theorem wordRank_decode (m width r : Nat) (hm : 0 < m) (bound : r < wordStates m width) :
    wordRank m (decodeWord m width r) = r := by
  induction width generalizing r with
  | zero =>
    have hr : r = 0 := by simp only [wordStates] at bound; omega
    simp [hr, decodeWord, wordRank]
  | succ n ih =>
    cases r with
    | zero => rfl
    | succ r =>
      have hr : r < m * wordStates m n := by simp only [wordStates] at bound; omega
      have hd : r / m < wordStates m n := (Nat.div_lt_iff_lt_mul hm).2 (by simpa [Nat.mul_comm] using hr)
      simp [decodeWord, wordRank, ih _ hd, Nat.mod_add_div]

theorem wordRank_lt_states (m width : Nat) (h : List Nat) (valid : ∀ a ∈ h, a < m)
    (fits : h.length ≤ width) : wordRank m h < wordStates m width := by
  induction width generalizing h with
  | zero =>
    have : h = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, wordRank, wordStates]
  | succ n ih =>
    cases h with
    | nil => simp only [wordRank, wordStates]; omega
    | cons a h =>
      have ha := valid a (by simp)
      have tail : ∀ b ∈ h, b < m := fun b hb => valid b (by simp [hb])
      have hr := ih h tail (by simpa using fits)
      have prod := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hr)
      rw [Nat.mul_succ] at prod
      simp only [wordRank, wordStates]
      omega

/-- Actions are returned in the order the caller applies them to the initial point. -/
def wordRead (m width age count payload : Nat) : List Nat :=
  (((decodeWord m width payload).drop age).take count).reverse

theorem wordRead_rank (m width age count : Nat) (h : List Nat)
    (valid : ∀ a ∈ h, a < m) (fits : h.length ≤ width) :
    wordRead m width age count (wordRank m h) = ((h.drop age).take count).reverse := by
  simp [wordRead, decodeWord_rank m width h valid, List.take_of_length_le fits]

end TaskMemBounded
