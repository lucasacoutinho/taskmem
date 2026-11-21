import Mathlib.Data.List.Induction
import Mathlib.Data.Quot

namespace CausalMemory

universe u v w z

variable {Event : Type u} {Query : Type v} {Answer : Query → Type w}

/-- Histories are lists in chronological order; a continuation is appended on the right. -/
structure Tasks (Event : Type u) (Query : Type v) (Answer : Query → Type w) where
  target : (q : Query) → List Event → Answer q

namespace Tasks

variable (T : Tasks Event Query Answer)

def Now (h k : List Event) : Prop := ∀ q, T.target q h = T.target q k

def Online (h k : List Event) : Prop :=
  ∀ u q, T.target q (h ++ u) = T.target q (k ++ u)

def Contextual (h k : List Event) : Prop :=
  ∀ a b q, T.target q (a ++ h ++ b) = T.target q (a ++ k ++ b)

def onlineSetoid : Setoid (List Event) where
  r := T.Online
  iseqv := ⟨by intro h u q; rfl, by intro h k e u q; exact (e u q).symm,
    by intro h k l e₁ e₂ u q; exact (e₁ u q).trans (e₂ u q)⟩

def contextualSetoid : Setoid (List Event) where
  r := T.Contextual
  iseqv := ⟨by intro h a b q; rfl, by intro h k e a b q; exact (e a b q).symm,
    by intro h k l e₁ e₂ a b q; exact (e₁ a b q).trans (e₂ a b q)⟩

abbrev OnlineState := Quotient T.onlineSetoid
abbrev Chunk := Quotient T.contextualSetoid

def onlineClass (h : List Event) : T.OnlineState := Quotient.mk _ h
def chunkClass (h : List Event) : T.Chunk := Quotient.mk _ h

theorem online_of_contextual {h k : List Event} (e : T.Contextual h k) : T.Online h k := by
  intro u q
  simpa using e [] u q

theorem now_of_online {h k : List Event} (e : T.Online h k) : T.Now h k := by
  intro q
  simpa using e [] q

theorem online_append {h k : List Event} (e : T.Online h k) (u : List Event) :
    T.Online (h ++ u) (k ++ u) := by
  intro v q
  simpa [List.append_assoc] using e (u ++ v) q

def advance (s : T.OnlineState) (u : List Event) : T.OnlineState :=
  Quotient.liftOn s (fun h => T.onlineClass (h ++ u))
    (fun _ _ e => Quotient.sound (T.online_append e u))

def update (s : T.OnlineState) (x : Event) : T.OnlineState := T.advance s [x]

def read (s : T.OnlineState) (q : Query) : Answer q :=
  Quotient.liftOn s (fun h => T.target q h)
    (fun _ _ e => T.now_of_online e q)

@[simp] theorem advance_class (h u : List Event) :
    T.advance (T.onlineClass h) u = T.onlineClass (h ++ u) := rfl

@[simp] theorem read_class (h : List Event) (q : Query) :
    T.read (T.onlineClass h) q = T.target q h := rfl

theorem advance_append (s : T.OnlineState) (u v : List Event) :
    T.advance s (u ++ v) = T.advance (T.advance s u) v := by
  induction s using Quotient.inductionOn with
  | _ h =>
    change T.onlineClass (h ++ (u ++ v)) = T.onlineClass ((h ++ u) ++ v)
    rw [List.append_assoc]

theorem contextual_append {h k : List Event} (e : T.Contextual h k)
    (a b : List Event) : T.Contextual (a ++ h ++ b) (a ++ k ++ b) := by
  intro p s q
  simpa [List.append_assoc] using e (p ++ a) (b ++ s) q

def multiply (x y : T.Chunk) : T.Chunk :=
  Quotient.liftOn₂ x y (fun h k => T.chunkClass (h ++ k)) (by
    intro h k h' k' eh ek
    apply Quotient.sound
    intro a b q
    calc
      T.target q (a ++ (h ++ k) ++ b) = T.target q (a ++ (h' ++ k) ++ b) := by
        simpa [List.append_assoc] using eh a (k ++ b) q
      _ = T.target q (a ++ (h' ++ k') ++ b) := by
        simpa [List.append_assoc] using ek (a ++ h') b q)

def chunkRead (s : T.Chunk) (q : Query) : Answer q :=
  Quotient.liftOn s (fun h => T.target q h) (by
    intro h k e
    simpa using e [] [] q)

@[simp] theorem multiply_class (h k : List Event) :
    T.multiply (T.chunkClass h) (T.chunkClass k) = T.chunkClass (h ++ k) := rfl

@[simp] theorem chunkRead_class (h : List Event) (q : Query) :
    T.chunkRead (T.chunkClass h) q = T.target q h := rfl

theorem multiply_assoc (x y z : T.Chunk) :
    T.multiply (T.multiply x y) z = T.multiply x (T.multiply y z) := by
  induction x using Quotient.inductionOn with | _ h =>
    induction y using Quotient.inductionOn with | _ k =>
      induction z using Quotient.inductionOn with | _ l =>
        change T.chunkClass ((h ++ k) ++ l) = T.chunkClass (h ++ (k ++ l))
        rw [List.append_assoc]

theorem multiply_empty_left (x : T.Chunk) : T.multiply (T.chunkClass []) x = x := by
  induction x using Quotient.inductionOn with | _ h => rfl

theorem multiply_empty_right (x : T.Chunk) : T.multiply x (T.chunkClass []) = x := by
  induction x using Quotient.inductionOn with | _ h =>
    change T.chunkClass (h ++ []) = T.chunkClass h
    rw [List.append_nil]

def effect (u : List Event) : T.OnlineState → T.OnlineState := fun s => T.advance s u

theorem effect_append (u v : List Event) : T.effect (u ++ v) = T.effect v ∘ T.effect u := by
  funext s
  exact T.advance_append s u v

theorem effect_eq_iff (u v : List Event) : T.effect u = T.effect v ↔ T.Contextual u v := by
  constructor
  · intro e a b q
    have eqclass : T.onlineClass (a ++ u) = T.onlineClass (a ++ v) := by
      simpa [effect] using congrFun e (T.onlineClass a)
    exact (Quotient.exact eqclass) b q
  · intro e
    funext s
    induction s using Quotient.inductionOn with
    | _ h =>
      apply Quotient.sound
      intro b q
      exact e h b q

end Tasks

/-- A deterministic causal memory; all retained history information is in its state. -/
structure Memory (Event : Type u) (State : Type z) where
  initial : State
  step : State → Event → State

namespace Memory

variable {State : Type z} (M : Memory Event State)

def runFrom (s : State) (h : List Event) : State := h.foldl M.step s

def run (h : List Event) : State := M.runFrom M.initial h

@[simp] theorem runFrom_append (s : State) (h k : List Event) :
    M.runFrom s (h ++ k) = M.runFrom (M.runFrom s h) k := by
  simp [runFrom, List.foldl_append]

@[simp] theorem run_append (h k : List Event) :
    M.run (h ++ k) = M.runFrom (M.run h) k := by
  simp [run, runFrom_append]

@[simp] theorem run_singleton_append (h : List Event) (x : Event) :
    M.run (h ++ [x]) = M.step (M.run h) x := by
  simp [runFrom]

def Reachable := {s : State // ∃ h, M.run h = s}

def reached (h : List Event) : M.Reachable := ⟨M.run h, ⟨h, rfl⟩⟩

def reachableStep (s : M.Reachable) (x : Event) : M.Reachable :=
  ⟨M.step s.val x, by
    obtain ⟨h, hh⟩ := s.property
    exact ⟨h ++ [x], (M.run_singleton_append h x).trans (congrArg (fun t => M.step t x) hh)⟩⟩

@[simp] theorem reachableStep_reached (h : List Event) (x : Event) :
    M.reachableStep (M.reached h) x = M.reached (h ++ [x]) := by
  apply Subtype.ext
  exact (M.run_singleton_append h x).symm

variable (T : Tasks Event Query Answer)

def Exact (read : (q : Query) → State → Answer q) : Prop :=
  ∀ h q, read q (M.run h) = T.target q h

theorem refines_online (read : (q : Query) → State → Answer q)
    (exact : M.Exact T read) {h k : List Event} (eqstate : M.run h = M.run k) :
    T.Online h k := by
  intro u q
  rw [← exact (h ++ u) q, ← exact (k ++ u) q, M.run_append, M.run_append, eqstate]

/-- Every exact memory maps its reachable states onto the minimal online quotient. -/
noncomputable def toOnline (read : (q : Query) → State → Answer q)
    (_exact : M.Exact T read) (s : M.Reachable) : T.OnlineState :=
  T.onlineClass (Classical.choose s.property)

theorem toOnline_reached (read : (q : Query) → State → Answer q)
    (exact : M.Exact T read) (h : List Event) :
    M.toOnline T read exact (M.reached h) = T.onlineClass h := by
  apply Quotient.sound
  apply M.refines_online T read exact
  exact Classical.choose_spec (M.reached h).property

theorem toOnline_surjective (read : (q : Query) → State → Answer q)
    (exact : M.Exact T read) : Function.Surjective (M.toOnline T read exact) := by
  intro s
  induction s using Quotient.inductionOn with
  | _ h => exact ⟨M.reached h, M.toOnline_reached T read exact h⟩

theorem toOnline_read (read : (q : Query) → State → Answer q)
    (exact : M.Exact T read) (s : M.Reachable) (q : Query) :
    T.read (M.toOnline T read exact s) q = read q s.val := by
  obtain ⟨h, hh⟩ := s.property
  have hs : M.reached h = s := Subtype.ext hh
  subst s
  rw [M.toOnline_reached, Tasks.read_class]
  exact (exact h q).symm

theorem toOnline_unique (read : (q : Query) → State → Answer q)
    (exact : M.Exact T read) (f : M.Reachable → T.OnlineState)
    (commutes : ∀ h, f (M.reached h) = T.onlineClass h) :
    f = M.toOnline T read exact := by
  funext s
  obtain ⟨h, hh⟩ := s.property
  have hs : M.reached h = s := Subtype.ext hh
  subst s
  rw [commutes, M.toOnline_reached]

theorem toOnline_step (read : (q : Query) → State → Answer q)
    (exact : M.Exact T read) (s : M.Reachable) (x : Event) :
    M.toOnline T read exact (M.reachableStep s x) = T.update (M.toOnline T read exact s) x := by
  obtain ⟨h, hh⟩ := s.property
  have hs : M.reached h = s := Subtype.ext hh
  subst s
  rw [M.reachableStep_reached, M.toOnline_reached, M.toOnline_reached]
  rfl

end Memory

/-- The quotient itself is a recursively updated exact memory, with every state reachable. -/
def quotientMemory (T : Tasks Event Query Answer) : Memory Event T.OnlineState where
  initial := T.onlineClass []
  step := T.update

theorem quotientMemory_run (T : Tasks Event Query Answer) (h : List Event) :
    (quotientMemory T).run h = T.onlineClass h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h x ih =>
    rw [Memory.run_singleton_append, ih]
    rfl

theorem quotientMemory_exact (T : Tasks Event Query Answer) :
    (quotientMemory T).Exact T (fun q s => T.read s q) := by
  intro h q
  change T.read ((quotientMemory T).run h) q = T.target q h
  rw [quotientMemory_run, Tasks.read_class]

theorem quotientMemory_reachable (T : Tasks Event Query Answer) (s : T.OnlineState) :
    ∃ h, (quotientMemory T).run h = s := by
  induction s using Quotient.inductionOn with
  | _ h => exact ⟨h, quotientMemory_run T h⟩

/-- A homomorphic summary's kernel refines contextual equivalence. -/
theorem homomorphic_refines_contextual {S : Type z} (T : Tasks Event Query Answer)
    (encode : List Event → S) (combine : S → S → S)
    (read : (q : Query) → S → Answer q)
    (hom : ∀ h k, encode (h ++ k) = combine (encode h) (encode k))
    (exact : ∀ h q, read q (encode h) = T.target q h)
    {h k : List Event} (eqstate : encode h = encode k) : T.Contextual h k := by
  intro a b q
  rw [← exact (a ++ h ++ b) q, ← exact (a ++ k ++ b) q]
  simp only [hom, eqstate]

/-- A homomorphic representation factors onto the contextual quotient on its image. -/
noncomputable def homToChunk {S : Type z} (T : Tasks Event Query Answer)
    (encode : List Event → S) (s : {x : S // ∃ h, encode h = x}) : T.Chunk :=
  T.chunkClass (Classical.choose s.property)

theorem homToChunk_reached {S : Type z} (T : Tasks Event Query Answer)
    (encode : List Event → S) (combine : S → S → S)
    (read : (q : Query) → S → Answer q)
    (hom : ∀ h k, encode (h ++ k) = combine (encode h) (encode k))
    (exact : ∀ h q, read q (encode h) = T.target q h) (h : List Event) :
    homToChunk T encode ⟨encode h, ⟨h, rfl⟩⟩ = T.chunkClass h := by
  apply Quotient.sound
  apply homomorphic_refines_contextual T encode combine read hom exact
  exact Classical.choose_spec (show ∃ k, encode k = encode h from ⟨h, rfl⟩)

theorem homToChunk_surjective {S : Type z} (T : Tasks Event Query Answer)
    (encode : List Event → S) (combine : S → S → S)
    (read : (q : Query) → S → Answer q)
    (hom : ∀ h k, encode (h ++ k) = combine (encode h) (encode k))
    (exact : ∀ h q, read q (encode h) = T.target q h) :
    Function.Surjective (homToChunk T encode) := by
  intro c
  induction c using Quotient.inductionOn with
  | _ h => exact ⟨⟨encode h, ⟨h, rfl⟩⟩, homToChunk_reached T encode combine read hom exact h⟩

theorem homToChunk_combine {S : Type z} (T : Tasks Event Query Answer)
    (encode : List Event → S) (combine : S → S → S)
    (read : (q : Query) → S → Answer q)
    (hom : ∀ h k, encode (h ++ k) = combine (encode h) (encode k))
    (exact : ∀ h q, read q (encode h) = T.target q h)
    (a b : {x : S // ∃ h, encode h = x}) :
    homToChunk T encode ⟨combine a.val b.val, by
      obtain ⟨h, hh⟩ := a.property
      obtain ⟨k, hk⟩ := b.property
      exact ⟨h ++ k, (hom h k).trans (congrArg₂ combine hh hk)⟩⟩ =
      T.multiply (homToChunk T encode a) (homToChunk T encode b) := by
  obtain ⟨h, hh⟩ := a.property
  obtain ⟨k, hk⟩ := b.property
  have ha : (⟨encode h, ⟨h, rfl⟩⟩ : {x : S // ∃ h, encode h = x}) = a := Subtype.ext hh
  have hb : (⟨encode k, ⟨k, rfl⟩⟩ : {x : S // ∃ h, encode h = x}) = b := Subtype.ext hk
  subst a
  subst b
  have he : (⟨combine (encode h) (encode k), ⟨h ++ k, hom h k⟩⟩ : {x : S // ∃ h, encode h = x}) =
      ⟨encode (h ++ k), ⟨h ++ k, rfl⟩⟩ := Subtype.ext (hom h k).symm
  rw [he, homToChunk_reached T encode combine read hom exact,
    homToChunk_reached T encode combine read hom exact,
    homToChunk_reached T encode combine read hom exact, Tasks.multiply_class]

/-- A migration exists on reachable old states exactly when old equality implies new equality. -/
theorem migration_iff {Old : Type z} {New : Type*}
    (old : List Event → Old) (new : List Event → New) :
    (∃ f : {s : Old // ∃ h, old h = s} → New, ∀ h, f ⟨old h, ⟨h, rfl⟩⟩ = new h) ↔
      ∀ h k, old h = old k → new h = new k := by
  constructor
  · rintro ⟨f, hf⟩ h k eqstate
    have e : (⟨old h, ⟨h, rfl⟩⟩ : {s : Old // ∃ h, old h = s}) =
        ⟨old k, ⟨k, rfl⟩⟩ := Subtype.ext eqstate
    exact (hf h).symm.trans ((congrArg f e).trans (hf k))
  · intro refine
    let f : {s : Old // ∃ h, old h = s} → New := fun s => new (Classical.choose s.property)
    refine ⟨f, ?_⟩
    intro h
    exact refine _ _ (Classical.choose_spec (show ∃ k, old k = old h from ⟨h, rfl⟩))

/-- For recursive encoders, any history-correct migration also intertwines updates. -/
theorem migration_intertwines {Old : Type z} {New : Type*}
    (old : Memory Event Old) (new : Memory Event New)
    (f : old.Reachable → New) (correct : ∀ h, f (old.reached h) = new.run h)
    (s : old.Reachable) (x : Event) :
    f (old.reachableStep s x) = new.step (f s) x := by
  obtain ⟨h, hh⟩ := s.property
  have hs : old.reached h = s := Subtype.ext hh
  subst s
  rw [old.reachableStep_reached, correct, correct, new.run_singleton_append]

end CausalMemory
