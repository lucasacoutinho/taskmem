/-! Explicit settings for scoped agent memory. Repository identifiers come from the caller. -/
namespace ScopedAgentMemory

structure Repo where
  name : String
  deriving DecidableEq, Repr

def Repo.x : Repo := ⟨"X"⟩
def Repo.y : Repo := ⟨"Y"⟩

inductive Action | commit | push deriving DecidableEq, Repr
inductive Scope | general | project (repo : Repo) deriving DecidableEq, Repr
inductive Authority | unspecified | granted | denied deriving DecidableEq, Repr
inductive Style | earlyReturns | nested | named (term : String) deriving DecidableEq, Repr
inductive Check | errorPaths | migrations | named (term : String) deriving DecidableEq, Repr

structure Profile where
  authority : Repo → Action → Authority
  style : Scope → Option Style
  checks : Scope → Check → Bool

def Profile.effectiveStyle (p : Profile) (r : Repo) : Option Style :=
  (p.style (.project r)).orElse (fun _ => p.style .general)

def Profile.review (p : Profile) (r : Repo) (c : Check) : Bool :=
  p.checks .general c || p.checks (.project r) c

inductive Event
  | permission (repo : Repo) (action : Action) (status : Authority)
  | setStyle (scope : Scope) (value : Option Style)
  | addReview (scope : Scope) (check : Check)
  deriving DecidableEq, Repr

def Profile.empty : Profile := ⟨fun _ _ => .unspecified, fun _ => none, fun _ _ => false⟩

def Profile.apply (p : Profile) : Event → Profile
  | .permission r a status =>
    { p with authority := fun r' a' => if r' = r ∧ a' = a then status else p.authority r' a' }
  | .setStyle s value =>
    { p with style := fun s' => if s' = s then value else p.style s' }
  | .addReview s c =>
    { p with checks := fun s' c' => decide (s' = s ∧ c' = c) || p.checks s' c' }

/-- From an empty profile, the local and general readings of the same preference
give incompatible required answers in every other repository. -/
theorem unqualified_scope_needs_information (here other : Repo) (different : other ≠ here)
    (v : Style) : ¬ ∃ answer : Option Style,
    answer = (Profile.empty.apply (.setStyle .general (some v))).effectiveStyle other ∧
    answer = (Profile.empty.apply (.setStyle (.project here) (some v))).effectiveStyle other := by
  simp [Profile.effectiveStyle, Profile.apply, Profile.empty, different]

end ScopedAgentMemory
