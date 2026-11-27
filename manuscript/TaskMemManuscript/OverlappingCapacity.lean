import CausalMemory.BinaryPacking
import Mathlib.Tactic.Linarith

/-! The grid accumulator uses one of `N` equal-bin midpoints.  A suffix is
stored newest first.  Theorems below isolate the arithmetic, replay, and
finite packing arguments; see the handoff for the remaining obligations. -/
namespace TaskMemManuscript.OverlappingCapacity
open CausalMemory.Binary

noncomputable def midpoint (N i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / (2 * (N : ℝ))

def affine (r : ℝ) (b : Bool) (x : ℝ) : ℝ :=
  r * x + (if b then 1-r else 0)

/-- Newest-first replay: the tail is processed before the head. -/
def replay (r : ℝ) (bits : List Bool) (x : ℝ) : ℝ :=
  bits.foldr (fun b acc => affine r b acc) x

/-- Executable rational grid and newest-first delayed register.  The input
    point to `roundGrid` is in [0,1]; boundaries choose the higher bin. -/
def ratMidpoint (N i : ℕ) : ℚ := (2 * (i : ℚ) + 1) / (2 * (N : ℚ))

def ratAffine (r : ℚ) (b : Bool) (x : ℚ) : ℚ :=
  r * x + (if b then 1-r else 0)

def roundGrid (N : ℕ) (x : ℚ) : ℕ :=
  min (N-1) ((x * (N : ℚ)).num.toNat / (x * (N : ℚ)).den)

structure GridState where
  grid : ℕ
  suffix : List Bool
  deriving DecidableEq, Repr

def gridStart (D : ℕ) : GridState := ⟨0, List.replicate D false⟩

def gridPush (r : ℚ) (N D : ℕ) (s : GridState) (b : Bool) : GridState :=
  let leaving := if D = 0 then b else s.suffix.getD (D-1) false
  ⟨roundGrid N (ratAffine r leaving (ratMidpoint N s.grid)),
    (b :: s.suffix).take D⟩

def ratReplay (r : ℚ) (bits : List Bool) (x : ℚ) : ℚ :=
  bits.foldr (fun b acc => ratAffine r b acc) x

def gridQuery (r : ℚ) (N : ℕ) (s : GridState) (age : ℕ) : ℚ :=
  ratReplay r (s.suffix.drop age) (ratMidpoint N s.grid)

theorem gridStart_length (D : ℕ) : (gridStart D).suffix.length = D := by
  simp [gridStart]

theorem gridPush_length (r : ℚ) (N D : ℕ) (s : GridState) (b : Bool)
    (h : s.suffix.length = D) : (gridPush r N D s b).suffix.length = D := by
  simp [gridPush, h]

theorem roundGrid_lt (N : ℕ) (x : ℚ) (hN : 0 < N) : roundGrid N x < N := by
  unfold roundGrid
  have h := Nat.min_le_left (N-1) ((x * (N : ℚ)).num.toNat / (x * (N : ℚ)).den)
  omega

/-- Executable iteration accepts chronological input events. -/
def gridRun (r : ℚ) (N D : ℕ) (s : GridState) (events : List Bool) : GridState :=
  events.foldl (gridPush r N D) s

/-- Every reachable register has exactly D bits and an index below N. -/
theorem gridRun_bounded (r : ℚ) (N D : ℕ) (s : GridState) (events : List Bool)
    (hN : 0 < N) (hlen : s.suffix.length = D) (hgrid : s.grid < N) :
    (gridRun r N D s events).suffix.length = D ∧ (gridRun r N D s events).grid < N := by
  induction events generalizing s with
  | nil => simpa [gridRun] using And.intro hlen hgrid
  | cons b bs ih =>
    apply ih (gridPush r N D s b)
    · exact gridPush_length r N D s b hlen
    · exact roundGrid_lt N _ hN

/-- A bin's midpoint is within half a bin of any point in that bin. -/
theorem midpoint_error {N i : ℕ} {x : ℝ} (hN : 0 < N)
    (lo : (i : ℝ) / N ≤ x) (hi : x ≤ ((i : ℝ) + 1) / N) :
    |midpoint N i - x| ≤ 1 / (2 * (N : ℝ)) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hlo : (i : ℝ) ≤ x * N := (div_le_iff₀ hn).mp lo
  have hhi : x * N ≤ (i : ℝ) + 1 := (le_div_iff₀ hn).mp hi
  apply abs_le.mpr
  constructor <;> unfold midpoint <;> field_simp <;> nlinarith

/-- One rounded affine update preserves the error budget.  The rounding
premise is the concrete grid rounding error, not the desired invariant. -/
theorem grid_step_error {r ε δ x y q : ℝ} {b : Bool}
    (hr : 0 ≤ r) (old : |x-y| ≤ ε)
    (rounded : |q-affine r b x| ≤ δ) (budget : r*ε+δ ≤ ε) :
    |q-affine r b y| ≤ ε := by
  have hmul := mul_le_mul_of_nonneg_left old hr
  have ha : |affine r b x - affine r b y| ≤ r*ε := by
    have eq : affine r b x - affine r b y = r*(x-y) := by unfold affine; ring
    rw [eq, abs_mul, abs_of_nonneg hr]
    exact hmul
  have ht := abs_add_le (q-affine r b x) (affine r b x-affine r b y)
  have heq : (q-affine r b x) + (affine r b x-affine r b y) = q-affine r b y := by ring
  rw [heq] at ht
  linarith

/-- Replaying the same events contracts an initial discrepancy. -/
theorem replay_error {r x y ε : ℝ} (hr : 0 ≤ r) (bits : List Bool)
    (old : |x-y| ≤ ε) :
    |replay r bits x - replay r bits y| ≤ r ^ bits.length * ε := by
  induction bits with
  | nil => simpa [replay] using old
  | cons b bs ih =>
    have hm := mul_le_mul_of_nonneg_left ih hr
    have eq : affine r b (replay r bs x) - affine r b (replay r bs y) =
        r * (replay r bs x - replay r bs y) := by unfold affine; ring
    simp only [replay, List.foldr_cons, List.length_cons] at *
    rw [eq, abs_mul, abs_of_nonneg hr, pow_succ]
    nlinarith

/-- The first bin is a valid initial estimate of the zero state when its
half-width is within the error budget. -/
theorem grid_initial_error {N : ℕ} {ε : ℝ} (hN : 0 < N)
    (hbudget : 1 / (2 * (N : ℝ)) ≤ ε) : |midpoint N 0 - 0| ≤ ε := by
  have h := midpoint_error (i := 0) (x := 0) hN (by simp) (by positivity)
  linarith

/-- Iterated rounded updates preserve the error invariant when every concrete
rounding error obeys the stated half-bin bound. -/
theorem grid_invariant {r ε δ : ℝ} (hr : 0 ≤ r)
    (budget : r*ε+δ ≤ ε) (estimate truth : ℕ → ℝ) (bits : ℕ → Bool)
    (initial : |estimate 0-truth 0| ≤ ε)
    (true_step : ∀ n, truth (n+1) = affine r (bits n) (truth n))
    (rounding : ∀ n, |estimate (n+1)-affine r (bits n) (estimate n)| ≤ δ) :
    ∀ n, |estimate n-truth n| ≤ ε := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih =>
    rw [true_step]
    exact grid_step_error hr ih (rounding n) budget

/-- Replaying a newest-first suffix from the exact prefix gives its exact
binary-process value. -/
theorem replay_value (r : ℝ) (suffix older : List Bool) :
    replay r suffix (value r older) = value r (suffix ++ older) := by
  induction suffix with
  | nil => simp [replay]
  | cons b bs ih =>
    simp only [replay, List.foldr_cons, List.cons_append, value] at *
    rw [ih]
    rfl

/-- The delayed answer inherits the prefix error without increasing it. -/
theorem delayed_replay_error {r ε estimate : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (he : 0 ≤ ε) (older suffix : List Bool)
    (prefix_error : |estimate-value r older| ≤ ε) :
    |replay r suffix estimate - value r (suffix ++ older)| ≤ ε := by
  rw [← replay_value]
  have h := replay_error hr suffix prefix_error
  have hp := pow_le_one₀ hr hr1 (n := suffix.length)
  have hm := mul_le_mul_of_nonneg_right hp he
  linarith

/-- Same-time accuracy forces two histories in the same state to be close. -/
theorem clocked_same_state_close {M : Type*} {r ε : ℝ} {D : ℕ}
    {encode : List Bool → M} {read : M → ℕ → ℕ → ℝ}
    (accuracy : AccurateWithClock r ε D encode read) (h h' : List Bool) (j : ℕ)
    (hj : j ≤ D) (hjh : j ≤ h.length) (hjh' : j ≤ h'.length)
    (hlen : h.length = h'.length) (same : encode h = encode h') :
    |value r (h.drop j) - value r (h'.drop j)| ≤ 2*ε := by
  have a := accuracy h j hj hjh
  have b := accuracy h' j hj hjh'
  rw [same, hlen] at a
  rcases abs_le.mp a with ⟨a₁, a₂⟩
  rcases abs_le.mp b with ⟨b₁, b₂⟩
  apply abs_le.mpr
  constructor <;> linarith

/-- Pairwise-separated observations at a shared time yield an injection and
therefore a finite-state lower bound. -/
theorem separated_family_lower_bound {M I : Type*} [Fintype M] [Fintype I]
    {r ε : ℝ} {D : ℕ} (encode : List Bool → M) (read : M → ℕ → ℕ → ℝ)
    (accuracy : AccurateWithClock r ε D encode read) (history : I → List Bool)
    (same_time : ∀ a b, (history a).length = (history b).length)
    (separated : ∀ a b, a ≠ b → ∃ j, j ≤ D ∧ j ≤ (history a).length ∧
      j ≤ (history b).length ∧ 2*ε < |value r ((history a).drop j) - value r ((history b).drop j)|) :
    Fintype.card I ≤ Fintype.card M := by
  apply Fintype.card_le_of_injective (fun i => encode (history i))
  intro a b eq
  by_contra ne
  obtain ⟨j, hj, ha, hb, sep⟩ := separated a b ne
  have close := clocked_same_state_close accuracy (history a) (history b) j hj ha hb (same_time a b) eq
  linarith

/-- At fine tolerance, a common prefix plus equal-length suffixes is
recoverable from all retrospective answers. -/
private theorem suffix_equal_of_close {r ε : ℝ} (gap : 2 * ε < 1-r)
    (w w' p : List Bool) (hlen : w.length = w'.length)
    (close : ∀ j < w.length,
      |value r ((w ++ p).drop j) - value r ((w' ++ p).drop j)| ≤ 2*ε) : w = w' := by
  induction w generalizing w' with
  | nil =>
    cases w' with
    | nil => rfl
    | cons b w' => simp at hlen
  | cons b w ih =>
    cases w' with
    | nil => simp at hlen
    | cons b' w' =>
      have hlen' : w.length = w'.length := by simpa using hlen
      have tail_eq : w = w' := by
        apply ih w' hlen'
        intro j hj
        have hc := close (j+1) (by simp; omega)
        simpa [List.drop_succ_cons] using hc
      subst w'
      have hc := close 0 (by simp)
      simp only [List.cons_append, List.drop_zero, value] at hc
      rcases abs_le.mp hc with ⟨lo, hi⟩
      have hb : b = b' := by
        cases b <;> cases b' <;> simp_all <;> linarith
      simp [hb]

/-- A same-time separated prefix family and every D-bit suffix pack
`card I * 2^D` states, including for a clocked decoder. -/
theorem prefix_suffix_packing {M I : Type*} [Fintype M] [Fintype I]
    {r ε : ℝ} {D : ℕ} (encode : List Bool → M) (read : M → ℕ → ℕ → ℝ)
    (accuracy : AccurateWithClock r ε D encode read)
    (pre : I → List Bool)
    (same_length : ∀ a b, (pre a).length = (pre b).length)
    (separated : ∀ a b, a ≠ b → 2*ε < |value r (pre a) - value r (pre b)|)
    (gap : D = 0 ∨ 2*ε < 1-r) :
    2^D * Fintype.card I ≤ Fintype.card M := by
  classical
  let history (x : (Fin D → Bool) × I) : List Bool := List.ofFn x.1 ++ pre x.2
  have hlen (x : (Fin D → Bool) × I) : D ≤ (history x).length := by simp [history]
  have hsame (x y : (Fin D → Bool) × I) : (history x).length = (history y).length := by
    simp [history, same_length x.2 y.2]
  have hinj : Function.Injective (fun x => encode (history x)) := by
    intro x y eq
    have hc := clocked_same_state_close accuracy (history x) (history y) D le_rfl
      (hlen x) (hlen y) (hsame x y) eq
    have hp : x.2 = y.2 := by
      by_contra ne
      have hs := separated x.2 y.2 ne
      simp [history] at hc
      linarith
    have hw : x.1 = y.1 := by
      rcases gap with hz | hg
      · subst D
        funext i
        exact Fin.elim0 i
      · apply List.ofFn_injective
        apply suffix_equal_of_close hg (List.ofFn x.1) (List.ofFn y.1) (pre x.2)
        · simp
        · intro j hj
          have hjD : j < D := by simpa using hj
          have close := clocked_same_state_close accuracy (history x) (history y) j
            (by omega) (by have := hlen x; omega) (by have := hlen y; omega) (hsame x y) eq
          simpa [history, ← hp] using close
    exact Prod.ext hw hp
  have h := Fintype.card_le_of_injective (fun x => encode (history x)) hinj
  simpa using h

/-- A deterministic clockless transition repeats a state forever after a
collision on the all-one trajectory. -/
theorem collision_periodic {M : Type*} (state : ℕ → M) (next : M → M)
    (step : ∀ n, state (n+1) = next (state n)) {a b : ℕ} (hab : a < b)
    (same : state a = state b) (m : ℕ) : state (a + m*(b-a)) = state a := by
  have shifted : ∀ n, state (a+n) = state (b+n) := by
    intro n
    induction n with
    | zero => simpa using same
    | succ n ih =>
      have ha : a + (n+1) = (a+n)+1 := by omega
      have hb : b + (n+1) = (b+n)+1 := by omega
      rw [ha, hb, step, step, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    have h := shifted (m*(b-a))
    have heq : b + m*(b-a) = a + (m+1)*(b-a) := by
      rw [Nat.add_mul]
      simp only [Nat.one_mul]
      omega
    rw [heq] at h
    exact h.symm.trans ih

/-- Clockless all-ones trajectories of lengths 0..k have distinct states
whenever the earlier powers exceed the accuracy diameter. -/
theorem all_ones_clockless_lower_bound {M : Type*} [Fintype M]
    {r ε : ℝ} (hr : 0 < r) (hr1 : r < 1) (k : ℕ)
    (state : ℕ → M) (next : M → M) (read : M → ℝ)
    (step : ∀ n, state (n+1) = next (state n))
    (accuracy : ∀ n, |read (state n) - (1-r^n)| ≤ ε)
    (precision : ∀ a < k, 2*ε < r^a) :
    k+1 ≤ Fintype.card M := by
  have distinguish : ∀ (i j : Fin (k+1)), i.val < j.val → state i.val ≠ state j.val := by
    intro i j hij same
    have prec := precision i.val (by have := j.isLt; omega)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < r^i.val - 2*ε by linarith) hr1
    let t := i.val + (n+1)*(j.val-i.val)
    have hp : 1 ≤ j.val-i.val := by omega
    have ht : n ≤ t := by
      have hm := Nat.mul_le_mul_left (n+1) hp
      dsimp [t]
      nlinarith
    have hpow : r^t ≤ r^n := pow_le_pow_of_le_one (le_of_lt hr) (le_of_lt hr1) ht
    have hstate : state t = state i.val := collision_periodic state next step hij same (n+1)
    have ha := accuracy i.val
    have hb := accuracy t
    rw [hstate] at hb
    rcases abs_le.mp ha with ⟨ha₁, ha₂⟩
    rcases abs_le.mp hb with ⟨hb₁, hb₂⟩
    linarith
  have hinj : Function.Injective (fun i : Fin (k+1) => state i.val) := by
    intro i j same
    by_contra ne
    have hv : i.val ≠ j.val := by intro heq; apply ne; exact Fin.ext heq
    rcases lt_or_gt_of_ne hv with hij | hji
    · exact distinguish i j hij same
    · exact distinguish j i hji same.symm
  have h := Fintype.card_le_of_injective (fun i : Fin (k+1) => state i.val) hinj
  simpa using h

example : (gridPush (2/3) 3 0 ⟨1, []⟩ false).grid = 1 := by
  norm_num [gridPush, roundGrid, ratAffine, ratMidpoint]
example : gridQuery (3/4) 16 (gridPush (3/4) 16 2 (gridStart 2) true) 0 = 137/512 := by
  decide +kernel

#print axioms gridStart_length
#print axioms gridPush_length
#print axioms roundGrid_lt
#print axioms gridRun_bounded
#print axioms midpoint_error
#print axioms grid_initial_error
#print axioms grid_step_error
#print axioms replay_error
#print axioms grid_invariant
#print axioms replay_value
#print axioms delayed_replay_error
#print axioms clocked_same_state_close
#print axioms separated_family_lower_bound
#print axioms prefix_suffix_packing
#print axioms collision_periodic
#print axioms all_ones_clockless_lower_bound
end TaskMemManuscript.OverlappingCapacity
