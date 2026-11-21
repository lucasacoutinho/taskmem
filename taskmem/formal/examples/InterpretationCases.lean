import CausalMemory.ScopedInterpretation

open ScopedAgentMemory
namespace InterpretationCases

private def y : Context := {current := .y, repositories := [.x, .y], changeId := some "change-42"}
private def run (text : String) := interpret y Profile.empty text

private def expect {α : Type} [DecidableEq α] [Repr α] (name : String) (actual expected : α) :
    IO Unit := do
  unless actual = expected do
    throw (IO.userError s!"{name}: expected {repr expected}, got {repr actual}")

def check : IO Unit := do
  let both : Decision := .accepted [.remember (.permission .x .commit .granted),
    .remember (.permission .x .push .granted)]
  expect "named repository" (run "You may commit and push in repository X.") both
  expect "only a named repository" (run "I allow my agents to commit and push code only in repository X.") both
  let p := both.apply Profile.empty
  expect "no transfer" (p.authority .y .push) .unspecified
  expect "explicit denial" ((run "You may not push in Y.").apply p |>.authority .y .push) .denied
  expect "global check" (run "In every code review, check the error paths.")
    (.accepted [.remember (.addReview .general .errorPaths)])
  let compound := run "I generally prefer early returns. In X, use nested conditionals."
  expect "local override" ((compound.apply p).effectiveStyle .x) (some .nested)
  expect "inherited style" ((compound.apply p).effectiveStyle .y) (some .earlyReturns)
  let clear := run "Clear the style override in X."
  expect "restored default" ((clear.apply (compound.apply p)).effectiveStyle .x) (some .earlyReturns)
  expect "here means active repository" (run "Use early returns here.")
    (.accepted [.remember (.setStyle (.project .y) (some .earlyReturns))])
  let pending := run "I prefer early returns."
  expect "two plausible scopes" pending (.chooseScope .y (.style .earlyReturns))
  expect "global reply" (nextTurn y p pending "All my projects.")
    (.accepted [.remember (.setStyle .general (some .earlyReturns))])
  expect "local reply" (nextTurn y p pending "Only here.")
    (.accepted [.remember (.setStyle (.project .y) (some .earlyReturns))])
  expect "different active project" (nextTurn {y with current := .x} p pending "Only here.") pending
  expect "quoted scope reply" (nextTurn {y with source := .reported} p pending "Globally.") .reported
  expect "no implied Git action" (run "Finish up.") (.clarify .action)
  expect "no unrestricted repo" (run "You may push in every project.") (.clarify .repository)
  expect "missing repo" (run "You may push.") (.clarify .repository)
  expect "one change request" (run "Push this change to Y.") (.accepted [.current .request .y .push "change-42"])
  let request := run "Push this change to Y."
  expect "authorizes this push" (request.authorizesOnce .y .push "change-42") true
  expect "no future change" (request.authorizesOnce .y .push "change-43") false
  expect "no other action" (request.authorizesOnce .y .commit "change-42") false
  expect "no other repository" (request.authorizesOnce .x .push "change-42") false
  expect "permission authorizes this push"
    ((run "You may push in Y for this change.").authorizesOnce .y .push "change-42") true
  expect "one change permission" (run "You may push in Y for this change.")
    (.accepted [.current .permit .y .push "change-42"])
  expect "one change prohibition" (run "Don't push this change to Y.")
    (.accepted [.current .prohibit .y .push "change-42"])
  expect "duration unclear" (run "Don't push in Y.") (.clarify .duration)
  expect "current-change repo mismatch" (run "Push this change to X.") (.clarify .change)
  expect "missing change" (interpret {y with changeId := none} p "Push this change to Y.") (.clarify .change)
  let denied := (run "Never push in Y.").apply p
  expect "existing denial" (interpret y denied "Push this change to Y.") (.clarify .denied)
  expect "conflicting clauses" (run "Push this change to Y. Don't push this change to Y.") (.clarify .denied)
  expect "conflicting standing rules" (run "Never push in Y. You may push in Y.") (.clarify .denied)
  expect "new turn can revise a standing rule" ((interpret y denied "You may push in Y.").apply denied |>.authority .y .push)
    .granted
  expect "reported grant" (interpret {y with source := .reported} p "You may push in Y.") .reported
  expect "hypothetical" (run "Let's say I allowed my agents to push and commit code at repository X, but never authorized Y.") .reported
  expect "absence is not denial" (run "I haven't authorized pushes in Y.") .reported
  expect "whole-turn rollback" ((run "You may push in Y. Except on Fridays.").apply p |>.authority .y .push)
    .unspecified
  for text in ["You may push in Y?", "If tests pass, you may push in Y.",
      "\"You may push in Y.\"", "You may push in Y except on Fridays.", "They say you may push in Y."] do
    expect text (((run text).apply p).authority .y .push) .unspecified
  let repo : Repo := ⟨"team/api.v2"⟩
  let custom := {y with repositories := [repo], reviewTerms := ["database rollbacks"]}
  expect "dotted repo and custom vocabulary"
    (interpret custom p "In repo team/api.v2, check database rollbacks.")
    (.accepted [.remember (.addReview (.project repo) (.named "database rollbacks"))])
  expect "ambiguous repository alias" (interpret {y with repositories := [⟨"y"⟩]} p "You may push in Y.")
    (.clarify .repository)

end InterpretationCases

def main : IO Unit := do
  InterpretationCases.check
  IO.println "Scoped interpretation cases passed."
