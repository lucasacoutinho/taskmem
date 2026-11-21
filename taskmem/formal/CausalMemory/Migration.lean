import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.EquivFin

namespace CausalMemory.Migration

universe u v w

variable {H : Type u} {O : Type v} {N : Type w}
variable (old : H → O) (new : H → N)

/-- The target values that occur over a given old state. -/
abbrev Fiber (o : O) := {n : N // ∃ h, old h = o ∧ new h = n}

instance [Finite N] (o : O) : Finite (Fiber old new o) :=
  Finite.of_injective Subtype.val Subtype.val_injective

/-- The auxiliary code is computed from the original history (or supplied by an
    informed source). The decoder sees only the old state and the code. `none`
    permits unused codes and unreachable old states, including empty targets. -/
def Feasible (K : ℕ) : Prop :=
  ∃ encode : H → Fin K, ∃ decode : O → Fin K → Option N,
    ∀ h, decode (old h) (encode h) = some (new h)

/-- In any valid migration, different target values over the same old state
    must use different auxiliary codes. -/
theorem fiber_injects_of_feasible {K : ℕ} (feasible : Feasible old new K) (o : O) :
    ∃ f : Fiber old new o → Fin K, Function.Injective f := by
  classical
  obtain ⟨encode, decode, correct⟩ := feasible
  let witness : Fiber old new o → H := fun n => Classical.choose n.property
  have spec (n : Fiber old new o) : old (witness n) = o ∧ new (witness n) = n.val :=
    Classical.choose_spec n.property
  refine ⟨fun n => encode (witness n), ?_⟩
  intro a b same
  apply Subtype.ext
  have ea := correct (witness a)
  have eb := correct (witness b)
  rw [(spec a).1, (spec a).2] at ea
  rw [(spec b).1, (spec b).2] at eb
  change encode (witness a) = encode (witness b) at same
  rw [same] at ea
  exact Option.some.inj (ea.symm.trans eb)

theorem fiber_bound_of_feasible [Finite N] {K : ℕ} (feasible : Feasible old new K) :
    ∀ o, Nat.card (Fiber old new o) ≤ K := by
  intro o
  obtain ⟨f, hf⟩ := fiber_injects_of_feasible old new feasible o
  simpa using Nat.card_le_card_of_injective f hf

/-- A finite fiber fitting in `K` symbols admits an injective local code. -/
noncomputable def localCode [Finite N] (K : ℕ)
    (bound : ∀ o, Nat.card (Fiber old new o) ≤ K) (o : O) : Fiber old new o → Fin K := by
  letI : Fintype (Fiber old new o) := Fintype.ofFinite _
  have le : Fintype.card (Fiber old new o) ≤ K := by
    simpa [Nat.card_eq_fintype_card] using bound o
  exact fun n => Fin.castLE le (Fintype.equivFin (Fiber old new o) n)

theorem localCode_injective [Finite N] (K : ℕ)
    (bound : ∀ o, Nat.card (Fiber old new o) ≤ K) (o : O) :
    Function.Injective (localCode old new K bound o) := by
  classical
  let _inst : Fintype (Fiber old new o) := Fintype.ofFinite _
  intro a b same
  apply (Fintype.equivFin (Fiber old new o)).injective
  apply Fin.val_injective
  have he := congrArg (fun i : Fin K => i.val) same
  exact he

/-- Decode any code that occurs in the fiber, and return `none` otherwise. -/
noncomputable def localDecode (K : ℕ) (o : O) (code : Fiber old new o → Fin K)
    (c : Fin K) : Option N := by
  classical
  exact if h : ∃ n, code n = c then some (Classical.choose h).val else none

theorem localDecode_code (K : ℕ) (o : O) (code : Fiber old new o → Fin K)
    (inj : Function.Injective code) (n : Fiber old new o) :
    localDecode old new K o code (code n) = some n.val := by
  classical
  unfold localDecode
  rw [dite_eq_left ⟨n, rfl⟩]
  congr 1
  exact congrArg Subtype.val (inj (Classical.choose_spec (show ∃ m, code m = code n from ⟨n, rfl⟩)))

theorem feasible_of_fiber_bound [Finite N] {K : ℕ}
    (bound : ∀ o, Nat.card (Fiber old new o) ≤ K) : Feasible old new K := by
  let code := localCode old new K bound
  refine ⟨fun h => code (old h) ⟨new h, ⟨h, rfl, rfl⟩⟩,
    fun o => localDecode old new K o (code o), ?_⟩
  intro h
  exact localDecode_code old new K (old h) (code (old h))
    (localCode_injective old new K bound (old h)) ⟨new h, ⟨h, rfl, rfl⟩⟩

/-- Exact auxiliary alphabet characterization, including `K = 0`. -/
theorem feasible_iff_fiber_bound [Finite N] (K : ℕ) :
    Feasible old new K ↔ ∀ o, Nat.card (Fiber old new o) ≤ K :=
  ⟨fiber_bound_of_feasible old new, feasible_of_fiber_bound old new⟩

/-- Zero auxiliary symbols work exactly when there are no histories to encode. -/
theorem zero_symbols_iff : Feasible old new 0 ↔ IsEmpty H := by
  constructor
  · rintro ⟨encode, _, _⟩
    exact ⟨fun h => Fin.elim0 (encode h)⟩
  · intro emptyHistories
    let _inst : IsEmpty H := emptyHistories
    exact ⟨fun h => isEmptyElim h, fun _ _ => none, fun h => isEmptyElim h⟩

/-- With one auxiliary value, migration is possible exactly when the target
    representation has already forgotten no distinctions needed by the new one. -/
theorem one_symbol_iff_refines : Feasible old new 1 ↔
    ∀ h k, old h = old k → new h = new k := by
  classical
  constructor
  · rintro ⟨encode, decode, correct⟩ h k same
    have hc : encode h = encode k := Subsingleton.elim _ _
    have eh := correct h
    have ek := correct k
    rw [same, hc] at eh
    exact Option.some.inj (eh.symm.trans ek)
  · intro refineKernel
    let encode : H → Fin 1 := fun _ => 0
    let decode : O → Fin 1 → Option N := fun o _ =>
      if p : ∃ h, old h = o then some (new (Classical.choose p)) else none
    refine ⟨encode, decode, ?_⟩
    intro h
    dsimp only [decode]
    rw [dite_eq_left ⟨h, rfl⟩]
    congr 1
    exact refineKernel _ _ (Classical.choose_spec (show ∃ k, old k = old h from ⟨h, rfl⟩))

/-- `b` auxiliary bits mean an alphabet of exactly `2 ^ b` values. -/
theorem bits_iff_fiber_bound [Finite N] (b : ℕ) :
    Feasible old new (2 ^ b) ↔ ∀ o, Nat.card (Fiber old new o) ≤ 2 ^ b :=
  feasible_iff_fiber_bound old new (2 ^ b)

end CausalMemory.Migration
