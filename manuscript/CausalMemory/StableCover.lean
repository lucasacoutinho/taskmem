import CausalMemory.Sufficiency
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

namespace CausalMemory.Cover

variable {E X Q Y : Type*} (world : Memory E X)

/-- Cells may overlap. The invariant only has to cover states reached from the initial state. -/
def Stable {I : Type*} (initial : I) (step : I → E → I) (cell : I → X → Prop) : Prop :=
  cell initial world.initial ∧ ∀ i x a, cell i x → cell (step i a) (world.step x a)

theorem stable_run {I : Type*} (mem : Memory E I) (cell : I → X → Prop)
    (hs : Stable world mem.initial mem.step cell) (h : List E) :
    cell (mem.run h) (world.run h) := by
  induction h using List.reverseRecOn with
  | nil => exact hs.1
  | append_singleton h a ih =>
    simpa only [Memory.run_singleton_append] using hs.2 _ _ a ih

/-- A cell needs a common acceptable answer for each query. This works for
arbitrary output spaces and losses, with no assumption that diameter controls radius. -/
theorem memory_iff_cover (I : Type*) (ok : X → Q → Y → Prop) :
    (∃ (mem : Memory E I) (read : I → Q → Y), ∀ h q, ok (world.run h) q (read (mem.run h) q)) ↔
    ∃ (mem : Memory E I) (cell : I → X → Prop), Stable world mem.initial mem.step cell ∧
      ∀ i q, ∃ y, ∀ x, cell i x → ok x q y := by
  classical
  constructor
  · rintro ⟨mem, read, good⟩
    refine ⟨mem, fun i x => ∃ h, mem.run h = i ∧ world.run h = x, ⟨⟨[], rfl, rfl⟩, ?_⟩, ?_⟩
    · rintro i x a ⟨h, rfl, rfl⟩
      exact ⟨h ++ [a], mem.run_singleton_append h a, world.run_singleton_append h a⟩
    · intro i q
      exact ⟨read i q, fun _ ⟨h, hi, hx⟩ => hi ▸ hx ▸ good h q⟩
  · rintro ⟨mem, cell, hs, centers⟩
    choose read valid using centers
    exact ⟨mem, read, fun h q => valid _ q _ (stable_run world mem cell hs h)⟩

private theorem real_center (s : Set ℝ) (ε : ℝ)
    (diam : ∀ a ∈ s, ∀ b ∈ s, |a-b| ≤ 2*ε) :
    ∃ c : ℝ, ∀ a ∈ s, |a-c| ≤ ε := by
  by_cases ne : s.Nonempty
  · obtain ⟨b, hb⟩ := ne
    have bounded : BddBelow s :=
      ⟨b-2*ε, fun a ha => by linarith [(abs_le.mp (diam b hb a ha)).2]⟩
    refine ⟨sInf s + ε, ?_⟩
    intro a ha
    have lo := csInf_le bounded ha
    have hi : a-2*ε ≤ sInf s := le_csInf ⟨b, hb⟩ fun z hz => by
      linarith [(abs_le.mp (diam a ha z hz)).2]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact ⟨0, fun a ha => (ne ⟨a, ha⟩).elim⟩

/-- The scalar diameter criterion holds even for globally unbounded observables.
Taking `I = Fin K` fixes the number of available memory states. -/
theorem scalar_memory_iff_diameter (I : Type*) (g : X → Q → ℝ) (ε : ℝ) :
    (∃ (mem : Memory E I) (read : I → Q → ℝ),
      ∀ h q, |g (world.run h) q - read (mem.run h) q| ≤ ε) ↔
    ∃ (mem : Memory E I) (cell : I → X → Prop), Stable world mem.initial mem.step cell ∧
      ∀ i q x x', cell i x → cell i x' → |g x q - g x' q| ≤ 2*ε := by
  rw [memory_iff_cover world I (fun x q y => |g x q - y| ≤ ε)]
  constructor
  · rintro ⟨mem, cell, hs, good⟩
    refine ⟨mem, cell, hs, ?_⟩
    intro i q x x' hx hx'
    obtain ⟨c, hc⟩ := good i q
    have := abs_sub_le (g x q) c (g x' q)
    rw [abs_sub_comm c] at this
    linarith [hc x hx, hc x' hx']
  · rintro ⟨mem, cell, hs, diam⟩
    refine ⟨mem, cell, hs, ?_⟩
    intro i q
    let s : Set ℝ := {y | ∃ x, cell i x ∧ g x q = y}
    have hdiam : ∀ a ∈ s, ∀ b ∈ s, |a-b| ≤ 2*ε := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
      exact diam i q x x' hx hx'
    obtain ⟨c, hc⟩ := real_center s ε hdiam
    exact ⟨c, fun x hx => hc _ ⟨x, hx, rfl⟩⟩

end CausalMemory.Cover
