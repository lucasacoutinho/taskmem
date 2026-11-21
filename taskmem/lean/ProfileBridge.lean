import CausalMemory.ScopedInterpretation
import CausalMemory.RecallSelection
import CausalMemory.TaskStatus
import Lean.Data.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean ScopedAgentMemory
namespace TaskMem

deriving instance ToJson, FromJson for Repo, Action, Scope, Authority, Style, Check, Event, Setting
deriving instance ToJson for Question, CurrentIntent

structure Pending where
  repo : Repo
  setting : Setting
  deriving ToJson, FromJson

def savePending : Decision → Option Pending
  | .chooseScope repo setting => some ⟨repo, setting⟩
  | _ => none

def restorePending (v : Option Pending) : Decision :=
  v.elim .reported (fun s => .chooseScope s.repo s.setting)

/-- The saved question suffices for the next user turn, even if its context changes. -/
theorem restart_next_turn (c : Context) (p : Profile) (d : Decision) (text : String) :
    nextTurn c p (restorePending (savePending d)) text = nextTurn c p d text := by
  cases d <;> simp [restorePending, savePending, nextTurn]

structure Request where
  events : List Event
  repository : String
  known : List String := []
  change : Option String := none
  direct : Bool := false
  text : Option String := none
  pending : Option Pending := none
  styles : List String := []
  checks : List String := []
  deriving FromJson

def durable : Decision → List Event
  | .accepted effects => effects.filterMap fun
      | .remember e => some e
      | .current .. => none
  | _ => []

/-- Reopening the journal after a turn recovers exactly the model's profile,
including hidden defaults. One-change effects never need to be journaled. -/
theorem replay_after_turn (history : List Event) (d : Decision) :
    (history ++ durable d).foldl Profile.apply Profile.empty =
      d.apply (history.foldl Profile.apply Profile.empty) := by
  rw [List.foldl_append]
  generalize history.foldl Profile.apply Profile.empty = p
  cases d with
  | accepted effects =>
    induction effects generalizing p with
    | nil => rfl
    | cons head tail ih =>
      cases head with
      | remember e => exact ih (p.apply e)
      | current => exact ih p
  | clarify | chooseScope | reported => rfl

private def styleText : Style → String
  | .earlyReturns => "early returns"
  | .nested => "nested conditionals"
  | .named t => t

private def checkText : Check → String
  | .errorPaths => "error paths"
  | .migrations => "migrations"
  | .named t => t

private def view (p : Profile) (events : List Event) (r : Repo) : Json := Id.run do
  let checks := events.filterMap fun
    | .addReview _ check => some check
    | _ => none
  return Json.mkObj [("repository", toJson r.name), ("commit", toJson (p.authority r .commit)),
    ("push", toJson (p.authority r .push)), ("style", toJson ((p.effectiveStyle r).map styleText)),
    ("review_checks", toJson ((checks.eraseDups.filter (p.review r)).map checkText))]

private def describe (d : Decision) : Json := Id.run do
  match d with
  | .accepted effects =>
    let current := effects.filterMap fun
      | .current intent r a id => some (Json.mkObj [("intent", toJson intent),
          ("repository", toJson r.name), ("action", toJson a), ("change", toJson id),
          ("authorized", toJson (d.authorizesOnce r a id))])
      | _ => none
    return Json.mkObj [("kind", "accepted"), ("remembered", toJson (durable d)), ("current", toJson current)]
  | .chooseScope r _ =>
    return Json.mkObj [("kind", "choose_scope"), ("repository", toJson r.name),
      ("question", toJson s!"Only in {r.name}, or in all your projects?")]
  | .clarify reason => return Json.mkObj [("kind", "clarify"), ("reason", toJson reason)]
  | .reported => return Json.mkObj [("kind", "reported")]

def respond (request : Request) : Json := Id.run do
  let r := Repo.mk request.repository
  let p := request.events.foldl Profile.apply Profile.empty
  let some text := request.text | return Json.mkObj [("profile", view p request.events r)]
  let ctx : Context := {
    current := r
    repositories := request.known.map Repo.mk
    changeId := request.change
    source := if request.direct then .directUser else .reported
    styleTerms := request.styles
    reviewTerms := request.checks }
  let previous := restorePending request.pending
  let d := nextTurn ctx p previous text
  return Json.mkObj [("decision", describe d), ("pending", toJson (savePending d)),
    ("events", toJson (durable d)), ("profile", view (d.apply p) (request.events ++ durable d) r)]

end TaskMem

run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in #[``CausalMemory.TaskStatus.selected_iff, ``CausalMemory.TaskStatus.eligible_iff,
      ``CausalMemory.TaskStatus.no_check_iff, ``CausalMemory.TaskStatus.replay_iff,
      ``CausalMemory.RecallSelection.choose_minimizes, ``TaskMem.restart_next_turn, ``TaskMem.replay_after_turn,
      ``unqualified_scope_needs_information, ``one_request_authorizes_exactly,
      ``consensus_ok_iff, ``reported_text_has_no_effect, ``clarification_preserves_profile,
      ``current_actions_preserve_profile, ``authority_preserved_without_event] do
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} depends on unexpected axiom {ax}"

def main (args : List String) : IO UInt32 := do
  if !args.isEmpty then
    if args == ["latest-check"] then
      let line ← (← IO.getStdin).getLine
      match Json.parse line >>= fromJson? (α := List CausalMemory.TaskStatus.Candidate) with
      | .ok xs => IO.println (toJson (CausalMemory.TaskStatus.latest xs)).compress; return 0
      | .error _ => IO.eprintln "Invalid task check candidates"; return 2
    if let ["select-recall", h, l, m] := args then
      if let (some hybrid, some lexical, some metric) := (h.toNat?, l.toNat?, m.toNat?) then
        let mode := CausalMemory.RecallSelection.choose ⟨hybrid, lexical, metric⟩
        IO.println (match mode with | .hybrid => "hybrid" | .lexical => "lexical" | .metric => "metric")
        return 0
    IO.eprintln "Expected select-recall and three nonnegative miss counts"
    return 2
  let line ← (← IO.getStdin).getLine
  match Json.parse line >>= fromJson? (α := TaskMem.Request) with
  | .ok request => IO.println (TaskMem.respond request).compress; return 0
  | .error _ => IO.eprintln "Invalid TaskMem profile request"; return 2
