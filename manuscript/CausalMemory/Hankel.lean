import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Basic.Real.Basic

/-! Finite-dimensional real linear realization of a scalar temporal kernel.
The state is read after incorporating the current input. -/

namespace CausalMemory.Hankel

abbrev Stream := ℕ → ℝ

def column (κ : Stream) (j : ℕ) : Stream := fun i => κ (i + j)

def columnSpan (κ : Stream) : Submodule ℝ Stream :=
  Submodule.span ℝ (Set.range (column κ))

def shift : Stream →ₗ[ℝ] Stream where
  toFun f i := f (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_column (κ : Stream) (j : ℕ) : shift (column κ j) = column κ (j + 1) := by
  ext i
  simp [shift, column, Nat.add_comm, Nat.add_left_comm]

theorem shift_mem_columnSpan (κ : Stream) (x : Stream) (hx : x ∈ columnSpan κ) :
    shift x ∈ columnSpan κ := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro x ⟨j, rfl⟩
    rw [shift_column]
    exact Submodule.subset_span ⟨j + 1, rfl⟩
  · simp
  · intro x y hx hy ihx ihy
    simpa using Submodule.add_mem (columnSpan κ) ihx ihy
  · intro a x hx ih
    simpa using Submodule.smul_mem (columnSpan κ) a ih

def spanShift (κ : Stream) : columnSpan κ →ₗ[ℝ] columnSpan κ :=
  shift.restrict (shift_mem_columnSpan κ)

def basisColumn (κ : Stream) (j : ℕ) : columnSpan κ :=
  ⟨column κ j, Submodule.subset_span ⟨j, rfl⟩⟩

def readZero (κ : Stream) : columnSpan κ →ₗ[ℝ] ℝ :=
  (LinearMap.proj 0).comp (columnSpan κ).subtype

@[simp] theorem spanShift_column (κ : Stream) (j : ℕ) :
    spanShift κ (basisColumn κ j) = basisColumn κ (j + 1) := by
  apply Subtype.ext
  exact shift_column κ j

theorem spanShift_pow_column_zero (κ : Stream) (n : ℕ) :
    (spanShift κ ^ n) (basisColumn κ 0) = basisColumn κ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, spanShift_column]

theorem canonical_coefficients (κ : Stream) (n : ℕ) :
    readZero κ ((spanShift κ ^ n) (basisColumn κ 0)) = κ n := by
  rw [spanShift_pow_column_zero]
  simp [readZero, basisColumn, column]

structure Realization (κ : Stream) where
  State : Type
  [stateGroup : AddCommGroup State]
  [stateModule : Module ℝ State]
  [stateFinite : Module.Finite ℝ State]
  A : State →ₗ[ℝ] State
  b : State
  c : State →ₗ[ℝ] ℝ
  coefficients : ∀ n, c ((A ^ n) b) = κ n

attribute [instance] Realization.stateGroup Realization.stateModule Realization.stateFinite

noncomputable def canonical (κ : Stream) [Module.Finite ℝ (columnSpan κ)] : Realization κ where
  State := columnSpan κ
  A := spanShift κ
  b := basisColumn κ 0
  c := readZero κ
  coefficients := canonical_coefficients κ

def observation {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (c : E →ₗ[ℝ] ℝ) : E →ₗ[ℝ] Stream :=
  LinearMap.pi fun i => c.comp (A ^ i)

theorem column_mem_observation_range (κ : Stream) (r : Realization κ) (j : ℕ) :
    column κ j ∈ (observation r.A r.c).range := by
  refine ⟨(r.A ^ j) r.b, ?_⟩
  ext i
  simp only [observation, LinearMap.pi_apply, LinearMap.comp_apply, column]
  rw [← Module.End.mul_apply, ← pow_add, r.coefficients]

theorem columnSpan_le_observation_range (κ : Stream) (r : Realization κ) :
    columnSpan κ ≤ (observation r.A r.c).range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  exact column_mem_observation_range κ r j

theorem columnSpan_finite_of_realization (κ : Stream) (r : Realization κ) :
    Module.Finite ℝ (columnSpan κ) := by
  exact Module.Finite.of_injective
    (Submodule.inclusion (columnSpan_le_observation_range κ r)) (Submodule.inclusion_injective _)

theorem realization_iff_finite_span (κ : Stream) :
    Nonempty (Realization κ) ↔ Module.Finite ℝ (columnSpan κ) := by
  constructor
  · rintro ⟨r⟩
    exact columnSpan_finite_of_realization κ r
  · intro h
    exact ⟨@canonical κ h⟩

theorem minimal_dimension (κ : Stream) (r : Realization κ) :
    Module.finrank ℝ (columnSpan κ) ≤ Module.finrank ℝ r.State := by
  calc
    _ ≤ Module.finrank ℝ (observation r.A r.c).range :=
      Submodule.finrank_mono (columnSpan_le_observation_range κ r)
    _ ≤ _ := LinearMap.finrank_range_le (observation r.A r.c)

/-- The canonical construction attains the lower bound, including dimension
zero when the column span is zero. -/
theorem canonical_is_minimal (κ : Stream) [Module.Finite ℝ (columnSpan κ)] :
    ∃ r : Realization κ, ∀ q : Realization κ,
      Module.finrank ℝ r.State ≤ Module.finrank ℝ q.State := by
  refine ⟨canonical κ, ?_⟩
  intro q
  exact minimal_dimension κ q

/-- Inputs are listed newest first. Prepending an input performs exactly one
state update, and the resulting state is read after that update. -/
def stateFromHistory {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (b : E) : List ℝ → E
  | [] => 0
  | u :: past => A (stateFromHistory A b past) + u • b

theorem stateFromHistory_eq_sum {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (b : E) (inputs : List ℝ) :
    stateFromHistory A b inputs =
      ∑ j ∈ Finset.range inputs.length, inputs.getD j 0 • ((A ^ j) b) := by
  induction inputs with
  | nil => simp [stateFromHistory]
  | cons u past ih =>
    simp only [stateFromHistory, ih, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_succ, List.getD_cons_zero, pow_zero, Module.End.one_apply]
    rw [map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [pow_succ', Module.End.mul_apply]

/-- Coefficients recover the exact causal convolution, with the head of the
history representing the current input and `κ 0` its after-update weight. -/
theorem after_update_convolution (κ : Stream) (r : Realization κ) (inputs : List ℝ) :
    r.c (stateFromHistory r.A r.b inputs) =
      ∑ j ∈ Finset.range inputs.length, κ j * inputs.getD j 0 := by
  rw [stateFromHistory_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul, r.coefficients]
  simp [smul_eq_mul, mul_comm]

/-- An impulse at age `n`, in newest-first order. -/
def impulseHistory (n : ℕ) : List ℝ := List.replicate n 0 ++ [1]

theorem impulse_state {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (b : E) (n : ℕ) :
    stateFromHistory A b (impulseHistory n) = (A ^ n) b := by
  induction n with
  | zero => simp [impulseHistory, stateFromHistory]
  | succ n ih =>
    change A (stateFromHistory A b (impulseHistory n)) + (0 : ℝ) • b = (A ^ (n + 1)) b
    simp [ih, pow_succ', Module.End.mul_apply]

theorem impulse_convolution (κ : Stream) (n : ℕ) :
    (∑ j ∈ Finset.range (impulseHistory n).length,
      κ j * (impulseHistory n).getD j 0) = κ n := by
  induction n generalizing κ with
  | zero => simp [impulseHistory]
  | succ n ih =>
    change (∑ j ∈ Finset.range ((0 : ℝ) :: impulseHistory n).length,
      κ j * ((0 : ℝ) :: impulseHistory n).getD j 0) = κ (n + 1)
    simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_succ,
      List.getD_cons_zero, mul_zero, add_zero]
    exact ih (fun j => κ (j + 1))

/-- Agreement with the causal convolution on every finite input history forces
all impulse-response coefficients, independently of the state's dimension. -/
theorem coefficients_of_convolution {E : Type} [AddCommGroup E] [Module ℝ E]
    (κ : Stream) (A : E →ₗ[ℝ] E) (b : E) (c : E →ₗ[ℝ] ℝ)
    (h : ∀ inputs : List ℝ, c (stateFromHistory A b inputs) =
      ∑ j ∈ Finset.range inputs.length, κ j * inputs.getD j 0) :
    ∀ n, c ((A ^ n) b) = κ n := by
  intro n
  have hn := h (impulseHistory n)
  rw [impulse_state, impulse_convolution] at hn
  exact hn

theorem zero_kernel_span : columnSpan (fun _ => 0) = ⊥ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨j, rfl⟩
    change column (fun _ => 0) j = 0
    ext i
    rfl
  · exact bot_le

example : Module.finrank ℝ (columnSpan (fun _ => 0)) = 0 := by
  rw [zero_kernel_span]
  simp

end CausalMemory.Hankel
