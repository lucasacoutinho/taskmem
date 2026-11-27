import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Four-stage log-loss identity on a finite probability space. Atoms have
nonnegative weights summing to one; zero-weight atoms are allowed. The reader
must assign strictly positive probability to every outcome that occurs at a
positive-weight atom. Thus this development covers finite real log losses, not
the infinite-divergence case of a zero-probability supported outcome. -/

namespace CausalMemory.LogLoss

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  normalized : ∑ ω, weight ω = 1

noncomputable def eventMass (p : FiniteLaw Ω) (event : Ω → Prop) : ℝ := by
  classical
  exact ∑ ω, if event ω then p.weight ω else 0

theorem eventMass_pos (p : FiniteLaw Ω) (event : Ω → Prop) (ω : Ω)
    (hw : 0 < p.weight ω) (he : event ω) : 0 < eventMass p event := by
  classical
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun x => if event x then p.weight x else 0)
    (fun x _ => by split <;> simp_all [p.nonneg x]) (Finset.mem_univ ω)
  simp only [he, ite_true] at h
  exact lt_of_lt_of_le hw h

/-- Conditional probability of the observed target given the observed view and
query, computed as a ratio of finite atomic event masses. -/
noncomputable def posterior {Y V Q : Type*} (p : FiniteLaw Ω)
    (target : Ω → Y) (view : Ω → V) (query : Ω → Q) (ω : Ω) : ℝ :=
  eventMass p (fun x => target x = target ω ∧ view x = view ω ∧ query x = query ω) /
    eventMass p (fun x => view x = view ω ∧ query x = query ω)

theorem posterior_pos {Y V Q : Type*} (p : FiniteLaw Ω)
    (target : Ω → Y) (view : Ω → V) (query : Ω → Q) (ω : Ω)
    (hw : 0 < p.weight ω) : 0 < posterior p target view query ω := by
  apply div_pos
  · exact eventMass_pos p _ ω hw ⟨rfl, rfl, rfl⟩
  · exact eventMass_pos p _ ω hw ⟨rfl, rfl⟩

theorem eventMass_mono (p : FiniteLaw Ω) (event₁ event₂ : Ω → Prop)
    (h : ∀ ω, event₁ ω → event₂ ω) : eventMass p event₁ ≤ eventMass p event₂ := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro ω _
  by_cases h₁ : event₁ ω
  · simp [h₁, h ω h₁]
  · simp only [h₁, ite_false]
    split <;> simp [p.nonneg ω]

theorem posterior_le_one {Y V Q : Type*} (p : FiniteLaw Ω)
    (target : Ω → Y) (view : Ω → V) (query : Ω → Q) (ω : Ω)
    (hw : 0 < p.weight ω) : posterior p target view query ω ≤ 1 := by
  unfold posterior
  apply (div_le_one₀ (eventMass_pos p _ ω hw ⟨rfl, rfl⟩)).2
  apply eventMass_mono
  intro x hx
  exact ⟨hx.2.1, hx.2.2⟩

/-- A normalized answer distribution for each context and query. It can assign
zero to impossible answers, but supported answers must be positive in the
identity below. -/
structure Reader (C Q Y : Type*) [Fintype Y] where
  probability : C → Q → Y → ℝ
  nonneg : ∀ c q y, 0 ≤ probability c q y
  normalized : ∀ c q, ∑ y, probability c q y = 1

noncomputable def expected (p : FiniteLaw Ω) (f : Ω → ℝ) : ℝ := ∑ ω, p.weight ω * f ω

noncomputable def log₂ (x : ℝ) : ℝ := Real.log x / Real.log 2

noncomputable def conditionalEntropy {Y V Q : Type*} (p : FiniteLaw Ω)
    (target : Ω → Y) (view : Ω → V) (query : Ω → Q) : ℝ :=
  expected p (fun ω => -log₂ (posterior p target view query ω))

/-- Conditional mutual information written as an expected posterior log ratio.
The first view is the additional information, the second is the conditioning
view, and query is also conditioned on. -/
noncomputable def conditionalInformation {Y U V Q : Type*} (p : FiniteLaw Ω)
    (target : Ω → Y) (upstream : Ω → U) (downstream : Ω → V) (query : Ω → Q) : ℝ :=
  expected p (fun ω => log₂ (posterior p target (fun x => (upstream x, downstream x)) query ω /
    posterior p target downstream query ω))

/-- Expected reader divergence, expressed on target atoms. When the reader is a
normalized distribution, regrouping by context and query gives the conditional
KL divergence in the paper. -/
noncomputable def readerDivergence {Y V Q : Type*} (p : FiniteLaw Ω)
    (target : Ω → Y) (view : Ω → V) (query : Ω → Q) (reader : V → Q → Y → ℝ) : ℝ :=
  expected p (fun ω => log₂ (posterior p target view query ω / reader (view ω) (query ω) (target ω)))

noncomputable def readerLoss {Y V Q : Type*} (p : FiniteLaw Ω)
    (target : Ω → Y) (view : Ω → V) (query : Ω → Q) (reader : V → Q → Y → ℝ) : ℝ :=
  expected p (fun ω => -log₂ (reader (view ω) (query ω) (target ω)))

/-- Posterior screening off: once the upstream view and query are known, the
additional downstream view does not change the target posterior on support. -/
def ScreensOff {Y U V Q : Type*} (p : FiniteLaw Ω)
    (target : Ω → Y) (upstream : Ω → U) (downstream : Ω → V) (query : Ω → Q) : Prop :=
  ∀ ω, 0 < p.weight ω →
    posterior p target (fun x => (upstream x, downstream x)) query ω =
      posterior p target upstream query ω

theorem log₂_div {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log₂ (a / b) = log₂ a - log₂ b := by
  rw [log₂, log₂, log₂, Real.log_div ha hb]
  exact sub_div _ _ _

/-- Finite four-stage information pipeline identity. The hypotheses are
posterior equalities, not assumptions about entropies or information values. -/
theorem four_stage_identity {Y H A E C Q : Type*} (p : FiniteLaw Ω)
    (target : Ω → Y) (history : Ω → H) (admitted : Ω → A)
    (evidence : Ω → E) (context : Ω → C) (query : Ω → Q)
    (reader : C → Q → Y → ℝ)
    (hHA : ScreensOff p target history admitted query)
    (hAE : ScreensOff p target admitted evidence query)
    (hEC : ScreensOff p target evidence context query)
    (hreader : ∀ ω, 0 < p.weight ω → 0 < reader (context ω) (query ω) (target ω)) :
    readerLoss p target context query reader - conditionalEntropy p target history query =
      conditionalInformation p target history admitted query +
      conditionalInformation p target admitted evidence query +
      conditionalInformation p target evidence context query +
      readerDivergence p target context query reader := by
  unfold readerLoss conditionalEntropy conditionalInformation readerDivergence expected
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hw : p.weight ω = 0
  · simp [hw]
  · have hp : 0 < p.weight ω := lt_of_le_of_ne (p.nonneg ω) (Ne.symm hw)
    have hh := ne_of_gt (posterior_pos p target history query ω hp)
    have ha := ne_of_gt (posterior_pos p target admitted query ω hp)
    have he := ne_of_gt (posterior_pos p target evidence query ω hp)
    have hc := ne_of_gt (posterior_pos p target context query ω hp)
    have hr := ne_of_gt (hreader ω hp)
    dsimp only
    rw [hHA ω hp, hAE ω hp, hEC ω hp, log₂_div hh ha,
      log₂_div ha he, log₂_div he hc, log₂_div hc hr]
    ring

/-- The same identity for an explicitly normalized finite answer distribution.
Only supported observed targets are required to have positive reader mass. -/
theorem four_stage_probability_identity {Y H A E C Q : Type*} [Fintype Y]
    (p : FiniteLaw Ω) (target : Ω → Y) (history : Ω → H) (admitted : Ω → A)
    (evidence : Ω → E) (context : Ω → C) (query : Ω → Q) (reader : Reader C Q Y)
    (hHA : ScreensOff p target history admitted query)
    (hAE : ScreensOff p target admitted evidence query)
    (hEC : ScreensOff p target evidence context query)
    (hreader : ∀ ω, 0 < p.weight ω →
      0 < reader.probability (context ω) (query ω) (target ω)) :
    readerLoss p target context query reader.probability - conditionalEntropy p target history query =
      conditionalInformation p target history admitted query +
      conditionalInformation p target admitted evidence query +
      conditionalInformation p target evidence context query +
      readerDivergence p target context query reader.probability :=
  four_stage_identity p target history admitted evidence context query reader.probability
    hHA hAE hEC hreader

private noncomputable def fairPair : FiniteLaw (Fin 2) where
  weight := fun _ => 1 / 2
  nonneg := by intro ω; norm_num
  normalized := by norm_num [Fin.sum_univ_two]

example : posterior fairPair (fun ω => ω) (fun _ => ()) (fun _ => ()) 0 = 1 / 2 := by
  norm_num [posterior, eventMass, fairPair, Fin.sum_univ_two]

example : posterior fairPair (fun ω => ω) (fun ω => ω) (fun _ => ()) 0 = 1 := by
  norm_num [posterior, eventMass, fairPair, Fin.sum_univ_two]

end CausalMemory.LogLoss
