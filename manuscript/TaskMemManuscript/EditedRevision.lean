import Mathlib.Tactic

namespace TaskMemManuscript.EditedRevision

/-- An edit is recorded at its new namespace revision. -/
structure Edit where
  revision : Int
  sourceSeq : Int
  deriving DecidableEq, Repr

/-- Each effective fact edit contributes exactly one to the counter. -/
def editCount (edits : List Edit) (r : Int) : Nat :=
  (edits.filter fun e => e.revision ≤ r).length

def cutoff (edits : List Edit) (r : Int) : Int := r - (editCount edits r : Int)

def accepted (latest : Int) (edits : List Edit) (r : Int) : Bool :=
  decide (-1 ≤ r ∧ r ≤ latest) &&
    !(edits.any fun e => decide (r < e.revision ∧ e.sourceSeq ≤ cutoff edits r))

structure Row where
  space : String
  id : Nat
  seq : Int
  key : Option String
  value : Option String
  supersedes : Option Nat
  deriving DecidableEq, Repr

/-- Successors of every kind suppress a row, including tombstones. -/
def eligible (rows : List Row) (ns key : String) (s : Int) (e : Row) : Bool :=
  decide (e.space = ns ∧ e.seq ≤ s ∧ e.key = some key ∧ e.value ≠ none) &&
    !(rows.any fun n => decide (n.space = ns ∧ n.seq ≤ s ∧ n.supersedes = some e.id))

/-- Scan the candidate list, retaining the greatest sequence among eligible rows. -/
def choose (all : List Row) (ns key : String) (s : Int) : List Row → Option Row
  | [] => none
  | e :: rest =>
    let tail := choose all ns key s rest
    if eligible all ns key s e then
      match tail with
      | none => some e
      | some t => if t.seq < e.seq then some e else some t
    else tail

def visibleRows (rows : List Row) (s : Int) : List Row :=
  rows.filter fun e => e.seq ≤ s

def recorded (rows : List Row) (ns key : String) (s : Int) : Option String :=
  let visible := visibleRows rows s
  (choose visible ns key s visible).bind Row.value

/-- Editing a row beyond a pin's cutoff preserves that pin's entire recorded state. -/
theorem recorded_later_row_change (before after : List Row) (old new : Row)
    (ns key : String) (s : Int) (ho : s < old.seq) (hn : s < new.seq) :
    recorded (before ++ old :: after) ns key s = recorded (before ++ new :: after) ns key s := by
  simp [recorded, visibleRows, not_le.mpr ho, not_le.mpr hn]


inductive Literal where
  | equals (key value : String)
  | exists (key : String) (present : Bool)
  deriving Repr

def Literal.key : Literal → String
  | .equals k _ => k
  | .exists k _ => k

def holds (state : String → Option String) : Literal → Bool
  | .equals k v => state k == some v
  | .exists k b => (state k).isSome == b

/-- The independent specification is the conjunction over the whole query. -/
def specification (state : String → Option String) (claims : List Literal) : Bool :=
  claims.all (holds state)

/-- The verifier carries remaining fuel and previously inspected keys. -/
def verify (state : String → Option String) : List Literal → List String → Nat → Option Bool × Nat
  | [], _, fuel => (some true, fuel)
  | c :: cs, seen, fuel =>
    if c.key ∈ seen then
      if holds state c then verify state cs seen fuel else (some false, fuel)
    else
      match fuel with
      | 0 => (none, 0)
      | n + 1 =>
        if holds state c then verify state cs (c.key :: seen) n else (some false, n)

/-- Required distinct uninspected keys, independent of the literal values. -/
def needed : List Literal → List String → Nat
  | [], _ => 0
  | c :: cs, seen =>
    if c.key ∈ seen then needed cs seen else 1 + needed cs (c.key :: seen)

theorem verify_sound (state : String → Option String) (claims : List Literal)
    (seen : List String) (fuel : Nat) (answer : Bool)
    (h : (verify state claims seen fuel).1 = some answer) :
    answer = specification state claims := by
  induction claims generalizing seen fuel with
  | nil => simpa [verify, specification] using h
  | cons c cs ih =>
    by_cases hm : c.key ∈ seen
    · by_cases hc : holds state c
      · have hr := ih seen fuel (by simpa [verify, hm, hc] using h)
        simpa [specification, hc] using hr
      · simp [verify, hm, hc] at h
        simp [specification, hc, ← h]
    · cases fuel with
      | zero => simp [verify, hm] at h
      | succ n =>
        by_cases hc : holds state c
        · have hr := ih (c.key :: seen) n (by simpa [verify, hm, hc] using h)
          simpa [specification, hc] using hr
        · simp [verify, hm, hc] at h
          simp [specification, hc, ← h]

theorem verify_fuel_bound (state : String → Option String) (claims : List Literal)
    (seen : List String) (fuel : Nat) : (verify state claims seen fuel).2 ≤ fuel := by
  induction claims generalizing seen fuel with
  | nil => simp [verify]
  | cons c cs ih =>
    by_cases hm : c.key ∈ seen
    · by_cases hc : holds state c
      · simpa [verify, hm, hc] using ih seen fuel
      · simp [verify, hm, hc]
    · cases fuel with
      | zero => simp [verify, hm]
      | succ n =>
        by_cases hc : holds state c
        · simpa [verify, hm, hc] using Nat.le_trans (ih (c.key :: seen) n) (Nat.le_succ n)
        · simp [verify, hm, hc]

theorem verify_sufficient (state : String → Option String) (claims : List Literal)
    (seen : List String) (fuel : Nat) (h : needed claims seen ≤ fuel) :
    (verify state claims seen fuel).1 ≠ none := by
  induction claims generalizing seen fuel with
  | nil => simp [verify]
  | cons c cs ih =>
    by_cases hm : c.key ∈ seen
    · have hn : needed cs seen ≤ fuel := by simpa [needed, hm] using h
      by_cases hc : holds state c
      · simpa [verify, hm, hc] using ih seen fuel hn
      · simp [verify, hm, hc]
    · cases fuel with
      | zero => simp [needed, hm] at h
      | succ n =>
        have hn : needed cs (c.key :: seen) ≤ n := by
          have := h
          simp [needed, hm] at this
          omega
        by_cases hc : holds state c
        · simpa [verify, hm, hc] using ih (c.key :: seen) n hn
        · simp [verify, hm, hc]

/-- Successful pin validation encloses a verifier whose state is fixed at that cutoff. -/
def verifyRevision (latest : Int) (edits : List Edit) (rows : List Row)
    (ns : String) (r : Int) (claims : List Literal) (budget : Nat) : Option (Option Bool × Nat) :=
  if accepted latest edits r then
    some (verify (fun key => recorded rows ns key (cutoff edits r)) claims [] budget)
  else none

theorem verify_revision_sound (latest : Int) (edits : List Edit) (rows : List Row)
    (ns : String) (r : Int) (claims : List Literal) (budget : Nat) (answer : Bool)
    (remaining : Nat) (h : verifyRevision latest edits rows ns r claims budget = some (some answer, remaining)) :
    accepted latest edits r = true ∧
    answer = specification (fun key => recorded rows ns key (cutoff edits r)) claims := by
  unfold verifyRevision at h
  split at h
  next hp =>
    constructor
    · exact hp
    · apply verify_sound _ claims [] budget answer
      cases hv : verify (fun key => recorded rows ns key (cutoff edits r)) claims [] budget with
      | mk value left => simp [hv] at h ⊢; exact h.1
  next _ => simp at h

theorem verify_distinct_bound (state : String → Option String) (claims : List Literal)
    (seen : List String) (fuel : Nat) :
    fuel - (verify state claims seen fuel).2 ≤ needed claims seen := by
  induction claims generalizing seen fuel with
  | nil => simp [verify, needed]
  | cons c cs ih =>
    by_cases hm : c.key ∈ seen
    · by_cases hc : holds state c
      · simpa [verify, needed, hm, hc] using ih seen fuel
      · simp [verify, needed, hm, hc]
    · cases fuel with
      | zero => simp [verify]
      | succ n =>
        by_cases hc : holds state c
        · have hi := ih (c.key :: seen) n
          have hb := verify_fuel_bound state cs (c.key :: seen) n
          simp only [verify, needed, hm, hc, ↓reduceIte]
          omega
        · simp [verify, needed, hm, hc]

theorem choose_none_iff (all candidates : List Row) (ns key : String) (s : Int) :
    choose all ns key s candidates = none ↔
      ∀ e ∈ candidates, eligible all ns key s e = false := by
  induction candidates with
  | nil => simp [choose]
  | cons a rest ih =>
    by_cases ha : eligible all ns key s a = true
    · cases ht : choose all ns key s rest with
      | none => simp [choose, ha, ht]
      | some t =>
        by_cases hc : t.seq < a.seq <;> simp [choose, ha, ht, hc]
    · have hz : eligible all ns key s a = false := by cases h : eligible all ns key s a <;> simp_all
      simp [choose, hz, ih]

theorem choose_maximal (all candidates : List Row) (ns key : String) (s : Int)
    (winner : Row) (h : choose all ns key s candidates = some winner) :
    winner ∈ candidates ∧ eligible all ns key s winner = true ∧
      ∀ e ∈ candidates, eligible all ns key s e = true → e.seq ≤ winner.seq := by
  induction candidates generalizing winner with
  | nil => simp [choose] at h
  | cons a rest ih =>
    by_cases ha : eligible all ns key s a = true
    · cases ht : choose all ns key s rest with
      | none =>
        have hw : winner = a := by simpa [choose, ha, ht] using h.symm
        subst winner
        refine ⟨by simp, ha, ?_⟩
        intro e he hel
        simp only [List.mem_cons] at he
        rcases he with rfl | he
        · exact le_refl _
        · have hn := (choose_none_iff all rest ns key s).1 ht e he
          simp [hel] at hn
      | some t =>
        have hi := ih t ht
        by_cases hc : t.seq < a.seq
        · have hw : winner = a := by simpa [choose, ha, ht, hc] using h.symm
          subst winner
          refine ⟨by simp, ha, ?_⟩
          intro e he hel
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact le_refl _
          · exact le_trans (hi.2.2 e he hel) (le_of_lt hc)
        · have hw : winner = t := by simpa [choose, ha, ht, hc] using h.symm
          subst winner
          refine ⟨by simp [hi.1], hi.2.1, ?_⟩
          intro e he hel
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · exact le_of_not_gt hc
          · exact hi.2.2 e he hel
    · have hz : eligible all ns key s a = false := by cases h : eligible all ns key s a <;> simp_all
      have ht : choose all ns key s rest = some winner := by simpa [choose, hz] using h
      have hi := ih winner ht
      refine ⟨by simp [hi.1], hi.2.1, ?_⟩
      intro e he hel
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · simp [hz] at hel
      · exact hi.2.2 e he hel

theorem tombstone_suppresses (rows : List Row) (ns key : String) (s : Int)
    (e tomb : Row) (hm : tomb ∈ rows) (hn : tomb.space = ns)
    (hs : tomb.seq ≤ s) (he : tomb.supersedes = some e.id) :
    eligible rows ns key s e = false := by
  have h : rows.any (fun n => decide (n.space = ns ∧ n.seq ≤ s ∧ n.supersedes = some e.id)) = true := by
    simp only [List.any_eq_true]
    exact ⟨tomb, hm, by simp [hn, hs, he]⟩
  simp only [eligible, h, Bool.not_true, Bool.and_false]

theorem cutoff_unaffected_by_later_edit (edits : List Edit) (r : Int) (e : Edit)
    (h : r < e.revision) : cutoff (e :: edits) r = cutoff edits r := by
  simp [cutoff, editCount, not_le.mpr h]

theorem later_edit_rejects_affected_pin (latest : Int) (edits : List Edit)
    (r : Int) (e : Edit) (hr : r < e.revision)
    (hs : e.sourceSeq ≤ cutoff edits r) :
    accepted latest (e :: edits) r = false := by
  have hc := cutoff_unaffected_by_later_edit edits r e hr
  simp only [accepted, List.any_cons, hc]
  simp [hr, hs]

theorem later_edit_preserves_unaffected_pin (latest : Int) (edits : List Edit)
    (r : Int) (e : Edit) (hr : r < e.revision)
    (hs : cutoff edits r < e.sourceSeq) (h : accepted latest edits r = true)
    (hl : latest ≤ e.revision) : accepted e.revision (e :: edits) r = true := by
  have hc := cutoff_unaffected_by_later_edit edits r e hr
  simp only [accepted, List.any_cons, hc]
  simp only [accepted, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · exact ⟨h.1.1, le_trans h.1.2 hl⟩
  · simpa [not_le.mpr hs] using h.2

/-- A at sequence 0, B at 1, then redact B at revision 2. -/
def exampleRows : List Row :=
  [{space := "alpha", id := 0, seq := 0, key := some "k", value := some "A", supersedes := none},
   {space := "alpha", id := 1, seq := 1, key := none, value := none, supersedes := some 0}]

def exampleEdits : List Edit := [{revision := 2, sourceSeq := 1}]

theorem example_redaction :
    accepted 2 exampleEdits 0 = true ∧
    recorded exampleRows "alpha" "k" (cutoff exampleEdits 0) = some "A" ∧
    accepted 2 exampleEdits 1 = false ∧
    accepted 2 exampleEdits 2 = true ∧
    recorded exampleRows "alpha" "k" (cutoff exampleEdits 2) = none := by
  decide

#print axioms recorded_later_row_change
#print axioms example_redaction
#print axioms verify_revision_sound
#print axioms verify_distinct_bound
#print axioms choose_none_iff
#print axioms choose_maximal
#print axioms cutoff_unaffected_by_later_edit
#print axioms later_edit_rejects_affected_pin
#print axioms later_edit_preserves_unaffected_pin
#print axioms verify_sound
#print axioms verify_fuel_bound
#print axioms verify_sufficient
#print axioms tombstone_suppresses

end TaskMemManuscript.EditedRevision
