import CausalMemory.ScopedProfile

/-! Controlled English interpretation for scoped memory. The caller supplies the
speaker role, repository inventory and (when available) the active change. -/
namespace ScopedAgentMemory

inductive Source | directUser | reported deriving DecidableEq, Repr

structure Context where
  current : Repo
  repositories : List Repo
  changeId : Option String := none
  source : Source := .directUser
  styleTerms : List String := []
  reviewTerms : List String := []

inductive CurrentIntent | request | permit | prohibit deriving DecidableEq, Repr

inductive Effect
  | remember (event : Event)
  | current (intent : CurrentIntent) (repo : Repo) (action : Action) (changeId : String)
  deriving DecidableEq, Repr

inductive Question
  | scope | repository | action | change | duration | denied | wording
  deriving DecidableEq, Repr

inductive Setting
  | style (value : Style)
  | review (check : Check)
  deriving DecidableEq, Repr

def Setting.event (s : Scope) : Setting → Event
  | .style v => .setStyle s (some v)
  | .review check => .addReview s check

inductive Decision
  | accepted (effects : List Effect)
  | clarify (why : Question)
  | chooseScope (repo : Repo) (setting : Setting)
  | reported
  deriving DecidableEq, Repr

def Effect.apply (p : Profile) : Effect → Profile
  | .remember e => p.apply e
  | .current .. => p

def Decision.apply (p : Profile) : Decision → Profile
  | .accepted effects => effects.foldl Effect.apply p
  | .clarify _ | .chooseScope .. | .reported => p

/-- A direct request and explicit permission both authorize their identified
action on the current change. This query concerns only the accepted turn. -/
def Decision.authorizesOnce (d : Decision) (r : Repo) (a : Action) (id : String) : Bool :=
  match d with
  | .accepted effects => decide (
      (.current .request r a id ∈ effects ∨ .current .permit r a id ∈ effects) ∧
        .current .prohibit r a id ∉ effects)
  | _ => false

theorem one_request_authorizes_exactly (r q : Repo) (a b : Action) (id other : String) :
    (Decision.accepted [.current .request r a id]).authorizesOnce q b other = true ↔
      q = r ∧ b = a ∧ other = id := by
  simp [Decision.authorizesOnce]

abbrev Plan := List Effect
private abbrev Words := List String
private abbrev Parsed (α : Type) := Except Question α

/-- Resolve scope only if every admissible reading yields the same effects. -/
def consensus (first : Plan) (others : List Plan) : Except Question Plan :=
  if others.all (· == first) then .ok first else .error .scope

theorem consensus_ok_iff (first : Plan) (others : List Plan) (p : Plan) :
    consensus first others = .ok p ↔ first = p ∧ ∀ q ∈ others, q = p := by
  by_cases h : others.all (· == first) = true
  · simp [consensus, h]
    rintro rfl q hq
    exact eq_of_beq (List.all_eq_true.mp h q hq)
  · simp only [consensus, h, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro bad; cases bad
    · rintro ⟨rfl, same⟩
      exact (h (List.all_eq_true.mpr (fun q hq => by simp [same q hq]))).elim

private def repoNamed (c : Context) (word : String) : Parsed Repo :=
  match ((c.current :: c.repositories).eraseDups.filter (fun r => r.name.toLower == word)) with
  | [r] => .ok r
  | _ => .error .repository

private def scopeWords (c : Context) : Words → Parsed Scope
  | ["here"] | ["in", "this", "project"] | ["in", "this", "repo"]
  | ["in", "this", "repository"] => .ok (.project c.current)
  | ["in", "all", "my", "projects"] | ["across", "all", "my", "projects"]
  | ["in", "every", "project"] | ["in", "every", "code", "review"]
  | ["in", "all", "repositories"] | ["globally"] => .ok .general
  | [prep, kind, name] => do
    if !["in","at","on","to","for"].contains prep || !["repository","repo","project"].contains kind
      then throw .wording
    return .project (← repoNamed c name)
  | [prep, name] => do
    if !["in","at","on","to","for"].contains prep then throw .wording
    return .project (← repoNamed c name)
  | _ => .error .wording

/-- Return the suffix after a known phrase. Unconsumed words must subsequently
parse as a scope, so arbitrary trailing qualifications cannot be discarded. -/
private def afterPhrase {α : Type} (entries : List (Words × α)) (words : Words) : Option (α × Words) :=
  entries.findSome? fun (phrase, v) =>
    if phrase.isPrefixOf words then some (v, words.drop phrase.length) else none

private def styles : List (Words × Style) :=
  [(["early","returns"], .earlyReturns), (["nested","conditionals"], .nested)]

private def checks : List (Words × Check) :=
  [(["error","paths"], .errorPaths), (["the","error","paths"], .errorPaths),
   (["migrations"], .migrations)]

private def vocabulary {α : Type} (builtins : List (Words × α)) (terms : List String)
    (named : String → α) : List (Words × α) :=
  let custom := terms.filterMap fun t =>
    let ws := (t.toLower.splitOn " ").filter (· != "")
    if ws.isEmpty || builtins.any (fun entry => entry.1 == ws) then none
    else some (ws, named (String.intercalate " " ws))
  (builtins ++ custom).mergeSort (fun a b => a.1.length ≥ b.1.length)

private def actions : List (Words × List Action) :=
  [(["commit","and","push"], [.commit,.push]), (["push","and","commit"], [.push,.commit]),
   (["commit"], [.commit]), (["push"], [.push])]

private def setting (c : Context) (preset : Option Scope) (suffix : Words)
    (value : Setting) : Parsed Plan := do
  let plan := fun s => [Effect.remember (value.event s)]
  match preset, suffix with
  | some s, [] => return plan s
  | none, [] => consensus (plan .general) [plan (.project c.current)]
  | none, _ => return plan (← scopeWords c suffix)
  | some s, _ =>
    if (← scopeWords c suffix) == s then return plan s else throw .scope

private def repoScope (c : Context) (preset : Option Scope) (suffix : Words) : Parsed Repo := do
  let scope ← match preset, suffix with
    | some s, [] => pure s
    | none, [] => throw .repository
    | none, _ => scopeWords c suffix
    | some _, _ => throw .scope
  match scope with
  | .project r => return r
  | .general => throw .repository

private def gitClause (c : Context) (preset : Option Scope) (authority : Option Authority)
    (words : Words) (durationUnclear := false) : Parsed Plan := do
  let some (ops, rest) := afterPhrase actions words | throw .wording
  let currentScope := match rest with
    | "this" :: "change" :: tail => some tail
    | _ => if ["for","this","change"].isSuffixOf rest then some (rest.take (rest.length-3))
           else none
  match currentScope with
  | some tail =>
    let r ← if tail.isEmpty && preset.isNone then pure c.current else repoScope c preset tail
    let some id := c.changeId | throw .change
    if r != c.current || id.isEmpty then throw .change
    let intent := match authority with
      | some .denied => CurrentIntent.prohibit
      | some .granted => .permit
      | _ => .request
    return ops.map fun a => .current intent r a id
  | none =>
    if durationUnclear then throw .duration
    let some auth := authority | throw .change
    let suffix := if rest.head? == some "code" then rest.drop 1 else rest
    let scopeSuffix := match suffix with
      | "only" :: prep :: rest => prep :: rest
      | ws => ws
    let r ← repoScope c preset scopeSuffix
    return ops.map fun a => .remember (.permission r a auth)

private def clause (c : Context) (preset : Option Scope) (words : Words) : Parsed Plan := do
  match words with
  | "i" :: "generally" :: "prefer" :: rest =>
    if preset.isSome && preset != some .general then throw .scope
    let some (v, tail) := afterPhrase (vocabulary styles c.styleTerms Style.named) rest | throw .wording
    setting c (some .general) tail (.style v)
  | "i" :: "prefer" :: rest | "use" :: rest =>
    let some (v, tail) := afterPhrase (vocabulary styles c.styleTerms Style.named) rest | throw .wording
    setting c preset tail (.style v)
  | "clear" :: "the" :: "style" :: "override" :: rest =>
    let r ← repoScope c preset rest
    return [.remember (.setStyle (.project r) none)]
  | "check" :: rest =>
    let some (v, tail) := afterPhrase (vocabulary checks c.reviewTerms Check.named) rest | throw .wording
    setting c preset tail (.review v)
  | "you" :: "may" :: "not" :: rest | "never" :: rest =>
    gitClause c preset (some .denied) rest
  | "do" :: "not" :: rest | "don't" :: rest => gitClause c preset (some .denied) rest true
  | "you" :: "may" :: rest | "i" :: "authorize" :: "you" :: "to" :: rest
  | "i" :: "allow" :: "my" :: "agents" :: "to" :: rest =>
    gitClause c preset (some .granted) rest
  | ["finish", "up"] => throw .action
  | _ => gitClause c preset none words

private def sentence (c : Context) (words : Words) : Parsed Plan := do
  let lead := words.takeWhile (· != ",")
  if lead.length == words.length then clause c none words
  else clause c (some (← scopeWords c lead)) (words.drop (lead.length+1))

/-- Only a period at a word boundary ends a sentence; a period inside a
repository name is retained. Question marks, negations and quotation marks
are never stripped to turn their contents into an affirmative instruction. -/
private def sentences (text : String) : List Words := Id.run do
  let normalized := String.ofList (text.toLower.toList.map (fun ch => if ch.isWhitespace then ' ' else ch))
  let words := ((normalized.replace "," " , ").splitOn " ").filter (· != "")
  let mut finished := []
  let mut current := []
  for w in words do
    if w.endsWith "." then
      let last := (w.dropEnd 1).toString
      unless last.isEmpty do current := last :: current
      finished := current.reverse :: finished
      current := []
    else current := w :: current
  return (if current.isEmpty then finished else current.reverse :: finished).reverse

private def conflicts (before after : Profile) (effects : Plan) : Effect → Bool
  | .remember (.permission r a .granted) => effects.contains (.remember (.permission r a .denied))
  | .current .request r a id | .current .permit r a id =>
    before.authority r a == .denied || after.authority r a == .denied ||
      effects.contains (.current .prohibit r a id)
  | _ => false

private def introducesReport (ws : Words) : Bool :=
  [["let's","say"], ["suppose"], ["for","example",","], ["i","was","told"],
   ["i","allowed","my","agents","to"], ["i","haven't","authorized"],
   ["i","have","not","authorized"], ["i","didn't","deny"]].any (·.isPrefixOf ws)

private def unresolvedScope (c : Context) (parts : List Words) : Decision := Id.run do
  let [ws] := parts | return .clarify .scope
  let .ok [Effect.remember event] := clause c (some .general) ws | return .clarify .scope
  let value : Setting ← match event with
    | .setStyle .general (some v) => pure (.style v)
    | .addReview .general check => pure (.review check)
    | _ => return .clarify .scope
  if let .ok localPlan := clause c (some (.project c.current)) ws then
    if localPlan == [.remember (value.event (.project c.current))] then
      return .chooseScope c.current value
  return .clarify .scope

/-- Interpret a complete turn atomically. Source attribution is caller-supplied;
only direct user instructions can produce memory writes or current-change requests. -/
def interpret (c : Context) (p : Profile) (text : String) : Decision := Id.run do
  if c.source == .reported then return .reported
  let parts := sentences text
  if parts.isEmpty then return .clarify .wording
  if introducesReport (parts.headD []) then return .reported
  match parts.mapM (sentence c) with
  | .error .scope => return unresolvedScope c parts
  | .error why => return .clarify why
  | .ok plans =>
    let effects := plans.flatten
    let after := effects.foldl Effect.apply p
    if effects.any (conflicts p after effects) then return .clarify .denied
    return .accepted effects

/-- A short answer can choose one of the two scopes offered for a preference or
review check. A new standalone instruction is interpreted afresh. -/
def nextTurn (c : Context) (p : Profile) (previous : Decision) (text : String) : Decision := Id.run do
  if c.source == .directUser then
    if let .chooseScope repo value := previous then
      if let [words] := sentences text then
        let ws := if words.head? == some "only" then words.drop 1 else words
        if ws == ["all","my","projects"] || ws == ["globally"] then
          return .accepted [.remember (value.event .general)]
        if let .ok s := scopeWords c ws then
          if s == .general || s == .project repo then return .accepted [.remember (value.event s)]
          return .chooseScope repo value
  return interpret c p text

theorem reported_text_has_no_effect (c : Context) (p : Profile) (t : String) :
    interpret { c with source := .reported } p t = .reported := by simp [interpret]

theorem clarification_preserves_profile (p : Profile) (q : Question) :
    (Decision.clarify q).apply p = p := rfl

theorem current_actions_preserve_profile (p : Profile) (intent : CurrentIntent) (r : Repo)
    (id : String) (ops : List Action) :
    (Decision.accepted (ops.map (fun a => Effect.current intent r a id))).apply p = p := by
  induction ops with
  | nil => rfl
  | cons a ops ih => exact ih

/-- The standing authority at a key can change only if a plan contains a
permission event naming that exact repository and action. -/
theorem authority_preserved_without_event (r : Repo) (a : Action) (effects : Plan) (p : Profile)
    (absent : ∀ s, Effect.remember (.permission r a s) ∉ effects) :
    ((Decision.accepted effects).apply p).authority r a = p.authority r a := by
  induction effects generalizing p with
  | nil => rfl
  | cons e rest ih =>
    change (rest.foldl Effect.apply (e.apply p)).authority r a = _
    have tail := ih (e.apply p) (fun s h => absent s (List.mem_cons_of_mem _ h))
    change (rest.foldl Effect.apply (e.apply p)).authority r a = _ at tail
    rw [tail]
    cases e with
    | current => rfl
    | remember event =>
      cases event with
      | setStyle | addReview => rfl
      | permission repo action status =>
        have different : ¬ (r = repo ∧ a = action) := by
          rintro ⟨rfl, rfl⟩
          exact absent status (List.mem_cons_self ..)
        simp [Effect.apply, Profile.apply, different]

end ScopedAgentMemory
