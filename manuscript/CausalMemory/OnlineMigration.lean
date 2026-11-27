import CausalMemory.Migration
import CausalMemory.Sufficiency

namespace CausalMemory.Migration

variable {E O N : Type*} (old : Memory E O) (new : Memory E N)

/-- An auxiliary register updated alongside the fixed old machine. Its
transition sees only the old state, the auxiliary symbol and the incoming event. -/
def augmented {K : ℕ} (initial : Fin K) (update : O → Fin K → E → Fin K) :
    Memory E (O × Fin K) where
  initial := (old.initial, initial)
  step s e := (old.step s.1 e, update s.1 s.2 e)

theorem augmented_old {K : ℕ} (initial : Fin K) (update : O → Fin K → E → Fin K)
    (h : List E) : ((augmented old initial update).run h).1 = old.run h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h e ih =>
    simp only [Memory.run_singleton_append]
    exact congrArg (fun o => old.step o e) ih

def OnlineFeasible (K : ℕ) : Prop :=
  ∃ (initial : Fin K) (update : O → Fin K → E → Fin K)
    (decode : O → Fin K → Option N), ∀ h,
    decode (old.run h) ((augmented old initial update).run h).2 = some (new.run h)

/-- For two fixed recursive designs, an optimal static auxiliary alphabet can
be maintained causally from the start, with the very same number of symbols. -/
theorem online_iff_static (K : ℕ) :
    OnlineFeasible old new K ↔ Feasible old.run new.run K := by
  classical
  constructor
  · rintro ⟨initial, update, decode, correct⟩
    exact ⟨fun h => ((augmented old initial update).run h).2, decode, correct⟩
  · rintro ⟨encode, decode, correct⟩
    -- Fix one code per reachable pair. Unreachable pairs may use any code.
    let code (o : O) (n : N) : Fin K :=
      if reach : ∃ h, old.run h = o ∧ new.run h = n then encode reach.choose else encode []
    have recover (h : List E) : decode (old.run h) (code (old.run h) (new.run h)) =
        some (new.run h) := by
      have reachable : ∃ w, old.run w = old.run h ∧ new.run w = new.run h := ⟨h, rfl, rfl⟩
      simp only [code, dite_eq_left reachable]
      have hw := correct reachable.choose
      rwa [reachable.choose_spec.1, reachable.choose_spec.2] at hw
    let update (o : O) (k : Fin K) (e : E) : Fin K :=
      match decode o k with
      | some n => code (old.step o e) (new.step n e)
      | none => k
    let initial := code old.initial new.initial
    let combined := augmented old initial update
    have tracks (h : List E) : (combined.run h).2 = code (old.run h) (new.run h) := by
      induction h using List.reverseRecOn with
      | nil => rfl
      | append_singleton h e ih =>
        simp only [Memory.run_singleton_append]
        change update (combined.run h).1 (combined.run h).2 e = _
        rw [show (combined.run h).1 = old.run h from augmented_old old initial update h, ih]
        simp only [update, recover]
    exact ⟨initial, update, decode, fun h => (congrArg (decode (old.run h)) (tracks h)).trans (recover h)⟩

/-- Exact additional bit budget for preserving the possibility of switching to
a specified target machine after any history. -/
theorem online_bits_iff_fiber_bound [Finite N] (b : ℕ) :
    OnlineFeasible old new (2^b) ↔ ∀ o, Nat.card (Fiber old.run new.run o) ≤ 2^b :=
  (online_iff_static old new (2^b)).trans (bits_iff_fiber_bound old.run new.run b)

variable {I : Type*} {S : I → Type*}

/-- Run all fixed candidate designs on the same event stream. -/
def portfolio (family : (i : I) → Memory E (S i)) : Memory E ((i : I) → S i) where
  initial := fun i => (family i).initial
  step states e := fun i => (family i).step (states i) e

theorem portfolio_run (family : (i : I) → Memory E (S i)) (h : List E) (i : I) :
    (portfolio family).run h i = (family i).run h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h e ih =>
    simp only [Memory.run_singleton_append]
    exact congrArg (fun s => (family i).step s e) ih

/-- A single auxiliary register permits any candidate to be selected after the
history is seen. Correlations among candidate states are counted only once. -/
theorem portfolio_bits_iff [Finite I] [∀ i, Finite (S i)]
    (family : (i : I) → Memory E (S i)) (b : ℕ) :
    (∃ (initial : Fin (2^b)) (update : O → Fin (2^b) → E → Fin (2^b))
        (get : O → Fin (2^b) → (i : I) → S i), ∀ h i,
        get (old.run h) ((augmented old initial update).run h).2 i = (family i).run h) ↔
      ∀ o, Nat.card (Fiber old.run (portfolio family).run o) ≤ 2^b := by
  rw [← online_bits_iff_fiber_bound]
  constructor
  · rintro ⟨initial, update, get, good⟩
    refine ⟨initial, update, fun o k => some (get o k), ?_⟩
    intro h
    apply congrArg some
    funext i
    exact (good h i).trans (portfolio_run family h i).symm
  · rintro ⟨initial, update, decode, good⟩
    refine ⟨initial, update, fun o k i =>
      ((decode o k).getD (portfolio family).initial) i, ?_⟩
    intro h i
    simp only [good, Option.getD_some, portfolio_run]

end CausalMemory.Migration
