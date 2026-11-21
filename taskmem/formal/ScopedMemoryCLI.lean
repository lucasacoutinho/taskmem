import CausalMemory.ScopedInterpretation

open ScopedAgentMemory

private def scopeText : Scope → String
  | .general => "all projects"
  | .project r => r.name

private def styleText : Style → String
  | .earlyReturns => "early returns"
  | .nested => "nested conditionals"
  | .named s => s

private def checkText : Check → String
  | .errorPaths => "error paths"
  | .migrations => "migrations"
  | .named s => s

private def actionText : Action → String
  | .commit => "commit"
  | .push => "push"

private def describeEffect : Effect → String
  | .remember (.permission r a s) =>
    let status := match s with
      | .granted => "granted"
      | .denied => "denied"
      | .unspecified => "unspecified"
    s!"Standing permission: {actionText a} in {r.name} = {status}."
  | .remember (.setStyle s (some v)) => s!"Style for {scopeText s}: {styleText v}."
  | .remember (.setStyle s none) => s!"Cleared the style override for {scopeText s}."
  | .remember (.addReview s v) => s!"Review check for {scopeText s}: {checkText v}."
  | .current intent r a id =>
    let kind := match intent with
      | .request => "One-time request"
      | .permit => "One-time permission"
      | .prohibit => "One-time prohibition"
    s!"{kind}: {actionText a} change {id} in {r.name}."

private def describe : Decision → String
  | .accepted effects => String.intercalate "\n" (effects.map describeEffect)
  | .reported => "Reported or hypothetical speech. No instruction applied."
  | .chooseScope r _ => s!"Should this apply only in {r.name}, or in all your projects?"
  | .clarify .scope => "Please restate each instruction with its intended scope."
  | .clarify .repository => "Which single known repository does this permission apply to?"
  | .clarify .action => "Which action are you requesting?"
  | .clarify .duration => "Does this apply only to this change, or as a standing rule?"
  | .clarify .change => "Which specific change in the active repository is this request for?"
  | .clarify .denied => "There is an explicit denial for that action. Please resolve the conflict."
  | .clarify .wording => "I could not interpret the whole instruction. Please rephrase it."

private def usage := "Usage: lake exe interpret CURRENT [--known REPO] [--change ID] " ++
  "[--style TERM] [--check TERM] [--reported] -- 'utterance' ['follow-up' ...]"

private def options (c : Context) : List String → Except String (Context × List String)
  | "--known" :: r :: xs => options {c with repositories := ⟨r⟩ :: c.repositories} xs
  | "--change" :: id :: xs => options {c with changeId := some id} xs
  | "--style" :: t :: xs => options {c with styleTerms := t :: c.styleTerms} xs
  | "--check" :: t :: xs => options {c with reviewTerms := t :: c.reviewTerms} xs
  | "--reported" :: xs => options {c with source := .reported} xs
  | "--" :: t :: ts => .ok (c, t::ts)
  | _ => .error usage

def main (args : List String) : IO UInt32 := do
  let repo :: rest := args | IO.eprintln usage; return 2
  let .ok (ctx, turns) := options {current := ⟨repo⟩, repositories := []} rest
    | IO.eprintln usage; return 2
  let mut p := Profile.empty
  let mut previous := Decision.reported
  for text in turns do
    let d := nextTurn ctx p previous text
    IO.println (describe d)
    p := d.apply p
    previous := d
  return 0
