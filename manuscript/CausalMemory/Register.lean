import CausalMemory.Binary

namespace CausalMemory.Binary

abbrev Bits (n : ℕ) := Fin n → Bool

/-- The entire retained state is an `s`-bit word. The initial state, update,
and decoder are fixed across all histories and times. -/
def Fits (r ε : ℝ) (D s : ℕ) : Prop :=
  ∃ (initial : Bits s) (push : Bool → Bits s → Bits s) (read : Bits s → ℕ → ℝ),
    Accurate r ε D (List.foldr push initial) read

def register (n : ℕ) (h : List Bool) : Bits n := fun i => h[i.val]?.getD false

def shift {n : ℕ} (b : Bool) (s : Bits n) : Bits n := fun i =>
  if i.val = 0 then b else s ⟨i.val - 1, by omega⟩

theorem register_is_causal (n : ℕ) (h : List Bool) :
    h.foldr shift (register n []) = register n h := by
  induction h with
  | nil => rfl
  | cons b h ih =>
    simp only [List.foldr_cons, ih]
    funext ⟨i, hi⟩
    cases i <;> simp [shift, register]

/-- Evaluate a cylinder at the midpoint of the unknown tail. -/
noncomputable def midpoint (r : ℝ) : ℕ → (ℕ → Bool) → ℝ
  | 0, _ => 1/2
  | k+1, f => r * midpoint r k (fun i => f (i+1)) + (if f 0 then 1-r else 0)

private theorem midpoint_congr {r : ℝ} (k : ℕ) {f g : ℕ → Bool}
    (agree : ∀ i < k, f i = g i) : midpoint r k f = midpoint r k g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    simp only [midpoint, agree 0 (by omega)]
    rw [ih (f := fun i => f (i+1)) (g := fun i => g (i+1)) (fun i hi => agree _ (by omega))]

theorem midpoint_error {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) (h : List Bool) :
    |midpoint r k (fun i => h[i]?.getD false) - value r h| ≤ r^k / 2 := by
  induction k generalizing h with
  | zero =>
    have := value_nonneg hr hr1 h
    have := value_le_one hr hr1 h
    simp only [midpoint, pow_zero, abs_le]
    constructor <;> linarith
  | succ k ih =>
    have unfold_value : value r h = r * value r h.tail + (if h[0]?.getD false then 1-r else 0) := by
      cases h <;> simp [value]
    have tailEq (i : ℕ) : h[i+1]?.getD false = h.tail[i]?.getD false := by
      cases h <;> simp
    rw [midpoint, unfold_value]
    simp_rw [tailEq]
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hr, pow_succ]
    calc
      _ ≤ r * (r^k / 2) := mul_le_mul_of_nonneg_left (ih h.tail) hr
      _ = _ := by ring

noncomputable def readRegister {n : ℕ} (r : ℝ) (k : ℕ) (s : Bits n) (j : ℕ) : ℝ :=
  midpoint r k (fun i => if h : j+i < n then s ⟨j+i, h⟩ else false)

/-- Explicit causal implementation with zero padding, including a query of the initial state. -/
theorem register_fits {r ε : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (D k s : ℕ)
    (budget : D+k ≤ s) (precision : r^k ≤ 2*ε) : Fits r ε D s := by
  refine ⟨register s [], shift, readRegister r k, ?_⟩
  intro h j hj _
  rw [register_is_causal]
  have agree : readRegister r k (register s h) j =
      midpoint r k (fun i => (h.drop j)[i]?.getD false) := by
    apply midpoint_congr
    intro i hi
    simp [show j+i < s by omega, register, List.getElem?_drop]
  rw [agree]
  exact (midpoint_error hr hr1 k (h.drop j)).trans (by linarith)

end CausalMemory.Binary
