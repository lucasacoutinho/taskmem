import TaskMemManuscript.GridAccuracy
import CausalMemory.Register
import Mathlib.Data.Nat.Log

namespace TaskMemManuscript.OverlapCapacityUpper
open TaskMemManuscript.OverlappingCapacity
open TaskMemManuscript.GridAccuracy (padded padded_length padded_next value_padded)
open CausalMemory.Binary

noncomputable def round (N : ℕ) (x : ℝ) : ℕ := min (N - 1) ⌊x * N⌋₊

lemma round_lt {N : ℕ} (hN : 0 < N) (x : ℝ) : round N x < N := by
  have h := Nat.min_le_left (N - 1) ⌊x * N⌋₊
  unfold round
  omega

theorem round_error {N : ℕ} {x : ℝ} (hN : 0 < N)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |OverlappingCapacity.midpoint N (round N x) - x| ≤ 1 / (2 * (N : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hf := Nat.floor_le (mul_nonneg hx0 (le_of_lt hn))
  have hf' := Nat.lt_floor_add_one (x * (N : ℝ))
  have hlo : ((round N x : ℕ) : ℝ) ≤ x * N := by
    exact le_trans (Nat.cast_le.mpr (Nat.min_le_right _ _)) hf
  have hhi : x * N ≤ ((round N x : ℕ) : ℝ) + 1 := by
    unfold round
    rcases le_total (N-1) ⌊x * (N : ℝ)⌋₊ with h | h
    · rw [min_eq_left h]
      have hn' : ((N-1 : ℕ) : ℝ) + 1 = N := by
        exact_mod_cast Nat.sub_add_cancel hN
      nlinarith
    · rw [min_eq_right h]
      linarith
  exact midpoint_error hN ((div_le_iff₀ hn).mpr hlo) ((le_div_iff₀ hn).mpr hhi)

lemma midpoint_range {N i : ℕ} (hN : 0 < N) (hi : i < N) :
    0 ≤ OverlappingCapacity.midpoint N i ∧ OverlappingCapacity.midpoint N i ≤ 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
  unfold OverlappingCapacity.midpoint
  constructor
  · positivity
  · apply (div_le_one (by positivity)).2
    linarith

lemma affine_range {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (b : Bool) :
    0 ≤ affine r b x ∧ affine r b x ≤ 1 := by
  have hmul0 := mul_nonneg hr0 hx0
  have hmul1 := mul_le_mul_of_nonneg_left hx1 hr0
  cases b <;> simp [affine] <;> constructor <;> linarith

theorem rounded_step {r ε : ℝ} {N i : ℕ} (b : Bool)
    (hN : 0 < N) (hi : i < N) (hr0 : 0 ≤ r) (hr1 : r < 1)
    {y : ℝ} (old : |OverlappingCapacity.midpoint N i - y| ≤ ε)
    (budget : 1 / (2 * (N : ℝ)) / (1-r) ≤ ε) :
    |OverlappingCapacity.midpoint N (round N (affine r b (OverlappingCapacity.midpoint N i))) - affine r b y| ≤ ε := by
  have hp : 0 < 1-r := by linarith
  have hb := (div_le_iff₀ hp).mp budget
  have step_budget : r * ε + 1 / (2 * (N : ℝ)) ≤ ε := by nlinarith
  obtain ⟨hx0, hx1⟩ := midpoint_range hN hi
  obtain ⟨ha0, ha1⟩ := affine_range hr0 (le_of_lt hr1) hx0 hx1 b
  exact grid_step_error hr0 old (round_error hN ha0 ha1) step_budget

abbrev State (N D : ℕ) := Fin N × Bits D

def suffix {N D : ℕ} (s : State N D) : List Bool := List.ofFn s.2

noncomputable def start {N D : ℕ} (hN : 0 < N) : State N D :=
  (⟨0, hN⟩, fun _ => false)

noncomputable def push {N D : ℕ} (hN : 0 < N) (r : ℝ) (b : Bool)
    (s : State N D) : State N D :=
  (⟨round N (affine r (if D = 0 then b else (suffix s).getD (D-1) false)
    (OverlappingCapacity.midpoint N s.1.val)), round_lt hN _⟩, shift b s.2)

noncomputable def query {N D : ℕ} (r : ℝ) (s : State N D) (j : ℕ) : ℝ :=
  replay r ((suffix s).drop j) (OverlappingCapacity.midpoint N s.1.val)

lemma suffix_shift {D : ℕ} (b : Bool) (f : Bits D) :
    List.ofFn (shift b f) = (b :: List.ofFn f).take D := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, shift, List.getElem_take]
    cases i with
    | zero => simp
    | succ i => simp

noncomputable def stateFor {N D : ℕ} (hN : 0 < N) (r : ℝ) (h : List Bool) : State N D :=
  h.foldr (push hN r) (start hN)

theorem state_invariant {r ε : ℝ} {N D : ℕ} (hN : 0 < N)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (budget : 1 / (2 * (N : ℝ)) / (1-r) ≤ ε) (h : List Bool) :
    suffix (stateFor (D := D) hN r h) = (padded D h).take D ∧
    |OverlappingCapacity.midpoint N (stateFor (D := D) hN r h).1.val - value r ((padded D h).drop D)| ≤ ε := by
  have hdelta : 0 ≤ 1 / (2 * (N : ℝ)) := by positivity
  have hbase : 1 / (2 * (N : ℝ)) ≤ ε := by
    have hd : 0 < 1-r := by linarith
    have hb := (div_le_iff₀ hd).mp budget
    have he : 0 ≤ ε := le_trans (div_nonneg hdelta (le_of_lt hd)) budget
    nlinarith
  induction h with
  | nil =>
    refine ⟨?_, ?_⟩
    · simp [stateFor, suffix, start, padded, List.ofFn_const]
    · simpa [stateFor, start, padded, value] using grid_initial_error hN hbase
  | cons b h ih =>
    obtain ⟨hs, he⟩ := ih
    have hp := padded_next D h b
    rw [← hs] at hp
    refine ⟨?_, ?_⟩
    · simp only [stateFor, List.foldr_cons, push, suffix]
      rw [suffix_shift]
      change (b :: suffix (stateFor (D := D) hN r h)).take D = _
      rw [hs]
      cases D with
      | zero => simp [padded]
      | succ d => simp [padded, List.take_take]
    · have step := rounded_step (if D = 0 then b else (suffix (stateFor (D := D) hN r h)).getD (D-1) false)
        hN (stateFor (D := D) hN r h).1.isLt hr0 hr1 he budget
      simp only [stateFor, List.foldr_cons, push]
      rw [hp]
      simpa [value, affine, stateFor] using step

theorem accuracy {r ε : ℝ} {N D : ℕ} (hN : 0 < N)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (budget : 1 / (2 * (N : ℝ)) / (1-r) ≤ ε) :
    Accurate r ε D (stateFor (D := D) hN r) (query r) := by
  intro h j hj hjh
  obtain ⟨hs, he⟩ := state_invariant hN hr0 hr1 budget h
  have heps : 0 ≤ ε := le_trans (abs_nonneg _) he
  have hlen : ((padded D h).take D).length = D := by
    simp [List.length_take, Nat.min_eq_left (padded_length D h)]
  have hsplit : (padded D h).drop j =
      ((padded D h).take D).drop j ++ (padded D h).drop D := by
    conv_lhs => rw [← List.take_append_drop D (padded D h)]
    rw [List.drop_append, hlen, Nat.sub_eq_zero_of_le hj]
    simp
  have htruth : value r ((padded D h).drop j) = value r (h.drop j) := by
    have hv := value_padded r (h.drop j) D
    simpa [padded, List.drop_append, Nat.sub_eq_zero_of_le hjh] using hv
  have hd := delayed_replay_error hr0 (le_of_lt hr1) heps ((padded D h).drop D)
    (((padded D h).take D).drop j) he
  rw [← hsplit, htruth] at hd
  simpa [query, hs] using hd

/-- The concrete grid and suffix have exactly N times 2^D states. -/
theorem state_card (N D : ℕ) : Fintype.card (State N D) = N * 2^D := by
  simp [State, Bits]

/-- Pack the finite machine into the requested number of actual bits. -/
theorem fits_of_budget {r ε : ℝ} {N D : ℕ} (hN : 0 < N)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (budget : 1 / (2 * (N : ℝ)) / (1-r) ≤ ε) :
    Fits r ε D (D + Nat.clog 2 N) := by
  classical
  let _ : Nonempty (State N D) := ⟨start hN⟩
  have hc : Fintype.card (State N D) ≤ Fintype.card (Bits (D + Nat.clog 2 N)) := by
    rw [state_card]
    simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_add]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) N
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (2^D) hp
  let e : State N D ↪ Bits (D + Nat.clog 2 N) := Classical.choice (Function.Embedding.nonempty_of_card_le hc)
  let decode := Function.invFun e
  have de (s : State N D) : decode (e s) = s := Function.leftInverse_invFun e.injective s
  let step (b : Bool) (s : Bits (D + Nat.clog 2 N)) := e (push hN r b (decode s))
  have run (h : List Bool) : h.foldr step (e (start hN)) = e (stateFor hN r h) := by
    induction h with
    | nil => rfl
    | cons b h ih => simp only [List.foldr_cons, ih, step, de, stateFor]
  refine ⟨e (start hN), step, fun s j => query r (decode s) j, ?_⟩
  intro h j hj hjh
  change |query r (decode (h.foldr step (e (start hN)))) j - value r (h.drop j)| ≤ ε
  rw [run, de]
  exact accuracy hN hr0 hr1 budget h j hj hjh

/-- The manuscript's ceiling is positive and supplies the half-bin budget. -/
theorem ceiling_budget {r ε : ℝ} (hr1 : r < 1) (he : 0 < ε) :
    let N := ⌈1 / (2 * (1-r) * ε)⌉₊
    0 < N ∧ 1 / (2 * (N : ℝ)) / (1-r) ≤ ε := by
  dsimp
  have hr : 0 < 1-r := by linarith
  have hd : 0 < 2 * (1-r) * ε := by positivity
  have hx : 0 < 1 / (2 * (1-r) * ε) := by positivity
  have hn : 0 < ⌈1 / (2 * (1-r) * ε)⌉₊ := Nat.ceil_pos.mpr hx
  have hn' : (0 : ℝ) < ⌈1 / (2 * (1-r) * ε)⌉₊ := by exact_mod_cast hn
  have hc := Nat.le_ceil (1 / (2 * (1-r) * ε))
  refine ⟨hn, ?_⟩
  apply (div_le_iff₀ hr).mpr
  apply (div_le_iff₀ (by positivity : 0 < 2 * (⌈1 / (2 * (1-r) * ε)⌉₊ : ℝ))).mpr
  have hc' := (div_le_iff₀ hd).mp hc
  nlinarith

/-- Clockless upper capacity for arbitrary real decay in [0,1). -/
theorem overlapping_upper {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (he : 0 < ε) (D : ℕ) :
    Fits r ε D (D + Nat.clog 2 ⌈1 / (2 * (1-r) * ε)⌉₊) := by
  obtain ⟨hn, hb⟩ := ceiling_budget hr1 he
  exact fits_of_budget hn hr0 hr1 hb

#print axioms state_card
#print axioms fits_of_budget
#print axioms ceiling_budget
#print axioms overlapping_upper
#print axioms round_error
#print axioms rounded_step
#print axioms state_invariant
#print axioms accuracy
end TaskMemManuscript.OverlapCapacityUpper
