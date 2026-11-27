import CausalMemory.Sufficiency
import CausalMemory.ScopedProfile

/-! A worked instance of scoped memory. The input events are explicit instructions.
Style overrides use local precedence, review checks accumulate, and grants name
one repository and one action. -/
namespace ScopedAgentMemory

def memory : CausalMemory.Memory Event Profile where
  initial := Profile.empty
  step := Profile.apply

theorem permission_is_scoped (p : Profile) (r r' : Repo) (a a' : Action) (status : Authority)
    (different : r' ≠ r ∨ a' ≠ a) :
    (memory.step p (.permission r a status)).authority r' a' = p.authority r' a' := by
  have h : ¬ (r' = r ∧ a' = a) := fun eq => different.elim (· eq.1) (· eq.2)
  simp [memory, Profile.apply, h]

private def instructions : List Event :=
  [.setStyle .general (some .earlyReturns), .addReview .general .errorPaths,
   .permission .x .commit .granted, .permission .x .push .granted,
   .setStyle (.project .x) (some .nested), .addReview (.project .x) .migrations]

example :
    let p := memory.run instructions
    p.authority .x .commit = .granted ∧ p.authority .x .push = .granted ∧
    p.authority .y .push = .unspecified ∧ p.authority .y .commit = .unspecified ∧
    p.effectiveStyle .x = some .nested ∧ p.effectiveStyle .y = some .earlyReturns ∧
    p.review .x .errorPaths = true ∧ p.review .y .errorPaths = true ∧
    p.review .x .migrations = true ∧ p.review .y .migrations = false := by decide

example : (memory.run (instructions ++ [.permission .y .push .denied])).authority .y .push =
    .denied := by decide

private def styleInX : CausalMemory.Tasks Event Unit (fun _ => Option Style) where
  target _ h := (memory.run h).effectiveStyle .x

private def withOverride (general : Style) : List Event :=
  [.setStyle .general (some general), .setStyle (.project .x) (some .nested)]

/-- Today's style in X is identical in both histories. Clearing X's override is
a common future event that makes the general preference observable again. -/
theorem override_hides_but_preserves_default :
    styleInX.Now (withOverride .earlyReturns) (withOverride .nested) ∧
      ¬ styleInX.Online (withOverride .earlyReturns) (withOverride .nested) := by
  constructor
  · intro q; rfl
  · intro same
    have impossible := same [.setStyle (.project .x) none] ()
    change some Style.earlyReturns = some Style.nested at impossible
    cases impossible

end ScopedAgentMemory
