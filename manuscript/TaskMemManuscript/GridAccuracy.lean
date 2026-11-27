import TaskMemManuscript.OverlappingCapacity
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Semifield

namespace TaskMemManuscript.GridAccuracy
open TaskMemManuscript.OverlappingCapacity
open CausalMemory.Binary

lemma rat_floor_num (q : ℚ) (hq : 0 ≤ q) :
    q.num.toNat / q.den = ⌊q⌋₊ := by
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have heq : q = (q.num.toNat : ℚ) / q.den := by
    calc
      q = (q.num : ℚ) / q.den := q.num_div_den.symm
      _ = (q.num.toNat : ℚ) / q.den := by
        congr 1
        exact_mod_cast (Int.toNat_of_nonneg hn).symm
  conv_rhs => rw [heq]
  rw [Nat.floor_div_eq_div]

theorem roundGrid_error {N : ℕ} {x : ℚ} (hN : 0 < N)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |(ratMidpoint N (roundGrid N x) : ℝ) - (x : ℝ)| ≤ 1 / (2 * (N : ℝ)) := by
  have hnq : (0 : ℚ) < N := by exact_mod_cast hN
  have hnr : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 ≤ x * N := mul_nonneg hx0 (le_of_lt hnq)
  have hf := Nat.floor_le hq
  have hf' := Nat.lt_floor_add_one (x * (N : ℚ))
  have he : roundGrid N x = min (N-1) ⌊x * (N : ℚ)⌋₊ := by
    simp only [roundGrid, rat_floor_num _ hq]
  have hlo : ((roundGrid N x : ℕ) : ℚ) ≤ x * N := by
    rw [he]
    exact le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) hf
  have hhi : x * N ≤ ((roundGrid N x : ℕ) : ℚ) + 1 := by
    rw [he]
    rcases le_total (N-1) ⌊x * (N : ℚ)⌋₊ with h | h
    · rw [min_eq_left h]
      have hn : ((N-1 : ℕ) : ℚ) + 1 = N := by
        exact_mod_cast Nat.sub_add_cancel hN
      nlinarith
    · rw [min_eq_right h]
      linarith
  have hlo' : ((roundGrid N x : ℕ) : ℝ) ≤ (x : ℝ) * N := by exact_mod_cast hlo
  have hhi' : (x : ℝ) * N ≤ ((roundGrid N x : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  have hmid := midpoint_error (N := N) (i := roundGrid N x) (x := (x : ℝ)) hN
    ((div_le_iff₀ hnr).mpr hlo') ((le_div_iff₀ hnr).mpr hhi')
  simpa [midpoint, ratMidpoint] using hmid

lemma ratMidpoint_range {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    0 ≤ ratMidpoint N i ∧ ratMidpoint N i ≤ 1 := by
  have hn : (0 : ℚ) < N := by exact_mod_cast hN
  have hin : (i : ℚ) + 1 ≤ N := by exact_mod_cast hi
  unfold ratMidpoint
  constructor
  · positivity
  · apply (div_le_one (by positivity)).2
    linarith

lemma ratAffine_range {r x : ℚ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (b : Bool) :
    0 ≤ ratAffine r b x ∧ ratAffine r b x ≤ 1 := by
  have hmul0 := mul_nonneg hr0 hx0
  have hmul1 := mul_le_mul_of_nonneg_left hx1 hr0
  cases b <;> simp [ratAffine] <;> constructor <;> linarith

lemma cast_ratAffine (r x : ℚ) (b : Bool) :
    (ratAffine r b x : ℝ) = affine r b x := by
  cases b <;> simp [ratAffine, affine]

lemma cast_ratMidpoint (N i : ℕ) : (ratMidpoint N i : ℝ) = midpoint N i := by
  simp [ratMidpoint, midpoint]

/-- One actual grid transition preserves the error budget, with no rounding premise. -/
theorem rounded_step {r : ℚ} {ε y : ℝ} {N i : ℕ} (b : Bool)
    (hN : 0 < N) (hi : i < N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (old : |(ratMidpoint N i : ℝ) - y| ≤ ε)
    (budget : 1 / (2 * (N : ℝ)) / (1 - (r : ℝ)) ≤ ε) :
    |(ratMidpoint N (roundGrid N (ratAffine r b (ratMidpoint N i))) : ℝ) -
      affine r b y| ≤ ε := by
  have hrr0 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrr1 : (r : ℝ) < 1 := by exact_mod_cast hr1
  have hpos : 0 < 1 - (r : ℝ) := by linarith
  have hb := (div_le_iff₀ hpos).mp budget
  have step_budget : (r : ℝ) * ε + 1 / (2 * (N : ℝ)) ≤ ε := by nlinarith
  obtain ⟨hx0, hx1⟩ := ratMidpoint_range hN hi
  obtain ⟨ha0, ha1⟩ := ratAffine_range hr0 (le_of_lt hr1) hx0 hx1 b
  have rounding := roundGrid_error hN ha0 ha1
  rw [cast_ratAffine] at rounding
  exact grid_step_error hrr0 old rounding step_budget

def padded (D : ℕ) (h : List Bool) := h ++ List.replicate D false

def stateFor (r : ℚ) (N D : ℕ) (h : List Bool) : GridState :=
  gridRun r N D (gridStart D) h.reverse

lemma padded_length (D : ℕ) (h : List Bool) : D ≤ (padded D h).length := by
  simp [padded]

lemma padded_next (D : ℕ) (h : List Bool) (b : Bool) :
    (padded D (b :: h)).drop D =
      (if D = 0 then b else ((padded D h).take D).getD (D-1) false) ::
        (padded D h).drop D := by
  cases D with
  | zero => simp [padded]
  | succ d =>
    have hd : d < (padded (d+1) h).length := by have := padded_length (d+1) h; omega
    have ht : d < ((padded (d+1) h).take (d+1)).length := by simp [List.length_take]; omega
    have he := List.drop_eq_getElem_cons hd
    have hg : ((padded (d+1) h).take (d+1)).getD d false = (padded (d+1) h)[d] := by
      simp [List.getD, hd]
    simp only [padded, List.cons_append, List.drop_succ_cons, Nat.succ_ne_zero,
      ↓reduceIte, Nat.add_sub_cancel_right] at *
    rw [hg]
    exact he

lemma cast_ratReplay (r : ℚ) (bits : List Bool) (x : ℚ) :
    (ratReplay r bits x : ℝ) = replay r bits x := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [ratReplay, replay, List.foldr_cons] at *
    rw [cast_ratAffine, ih]

lemma value_padded (r : ℝ) (h : List Bool) (D : ℕ) :
    value r (padded D h) = value r h := by
  have hz : value r (List.replicate D false) = 0 := by
    induction D with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ, value, ih]
  induction h with
  | nil => simpa [padded, value] using hz
  | cons b h ih =>
    change r * value r (h ++ List.replicate D false) + (if b then 1-r else 0) =
      r * value r h + (if b then 1-r else 0)
    change value r (h ++ List.replicate D false) = value r h at ih
    rw [ih]

theorem state_invariant {r : ℚ} {ε : ℝ} {N D : ℕ} (hN : 0 < N)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (budget : 1 / (2 * (N : ℝ)) / (1 - (r : ℝ)) ≤ ε) (h : List Bool) :
    (stateFor r N D h).suffix = (padded D h).take D ∧
    (stateFor r N D h).grid < N ∧
    |(ratMidpoint N (stateFor r N D h).grid : ℝ) -
      value r ((padded D h).drop D)| ≤ ε := by
  have hrr0 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrr1 : (r : ℝ) < 1 := by exact_mod_cast hr1
  have hdelta : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hbase : 1 / (2 * (N : ℝ)) ≤ ε := by
    have hd : 0 < 1 - (r : ℝ) := by linarith
    have hb := (div_le_iff₀ hd).mp budget
    have he : 0 ≤ ε := le_trans (div_nonneg hdelta (le_of_lt hd)) budget
    nlinarith
  induction h with
  | nil =>
    simp only [stateFor, List.reverse_nil, gridRun, List.foldl_nil, gridStart]
    refine ⟨?_, hN, ?_⟩
    · simp [padded]
    · simpa [padded, cast_ratMidpoint, value] using grid_initial_error hN hbase
  | cons b h ih =>
    obtain ⟨hs, hi, he⟩ := ih
    have hrun : stateFor r N D (b :: h) = gridPush r N D (stateFor r N D h) b := by
      simp [stateFor, gridRun, List.reverse_cons, List.foldl_append]
    rw [hrun]
    refine ⟨?_, ?_, ?_⟩
    · cases D with
      | zero => simp [gridPush, padded]
      | succ d => simp [gridPush, hs, padded, List.take_take]
    · exact roundGrid_lt N _ hN
    · have step := rounded_step (if D = 0 then b else (stateFor r N D h).suffix.getD (D-1) false)
        hN hi hr0 hr1 he budget
      have hp := padded_next D h b
      rw [← hs] at hp
      simp only [gridPush]
      rw [hp]
      simpa [value, affine] using step

/-- The actual clockless grid machine answers every valid age within ε. -/
theorem grid_accuracy {r : ℚ} {ε : ℝ} {N D : ℕ} (hN : 0 < N)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (budget : 1 / (2 * (N : ℝ)) / (1 - (r : ℝ)) ≤ ε) :
    Accurate (r : ℝ) ε D (stateFor r N D)
      (fun s j => (gridQuery r N s j : ℝ)) := by
  intro h j hj hjh
  obtain ⟨hs, _, he⟩ := state_invariant hN hr0 hr1 budget h
  have hrr0 : (0 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrr1 : (r : ℝ) ≤ 1 := by exact_mod_cast le_of_lt hr1
  have heps : 0 ≤ ε := le_trans (abs_nonneg _) he
  have hlen : ((padded D h).take D).length = D := by
    simp [List.length_take, Nat.min_eq_left (padded_length D h)]
  have hsplit : (padded D h).drop j =
      ((padded D h).take D).drop j ++ (padded D h).drop D := by
    conv_lhs => rw [← List.take_append_drop D (padded D h)]
    rw [List.drop_append, hlen, Nat.sub_eq_zero_of_le hj]
    simp
  have htruth : value r ((padded D h).drop j) = value r (h.drop j) := by
    have hv := value_padded (r : ℝ) (h.drop j) D
    simpa [padded, List.drop_append, Nat.sub_eq_zero_of_le hjh] using hv
  have hd := delayed_replay_error hrr0 hrr1 heps ((padded D h).drop D)
    (((padded D h).take D).drop j) he
  rw [← hsplit, htruth] at hd
  simpa [gridQuery, cast_ratReplay, hs] using hd

#print axioms roundGrid_error
#print axioms rounded_step
#print axioms state_invariant
#print axioms grid_accuracy
end TaskMemManuscript.GridAccuracy
