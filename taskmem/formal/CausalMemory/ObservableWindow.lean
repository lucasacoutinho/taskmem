import Mathlib.Data.List.Induction
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

namespace CausalMemory.ObservableWindow

universe u v

variable {X : Type u}

/-- Observed symbols form a directed graph; the initial observation has a self-loop. -/
structure System (X : Type u) where
  initial : X
  edge : X → X → Prop
  initial_loop : edge initial initial

namespace System

variable (G : System X) (D : ℕ)

/-- Histories record events after the public initial observation, newest first.
    Past the beginning, the public initial observation is repeated. -/
def observation (G : System X) : List X → ℕ → X
  | [], _ => G.initial
  | x :: _, 0 => x
  | _ :: xs, n + 1 => observation G xs n

inductive Valid : List X → Prop
  | initial : Valid []
  | step {h : List X} {x : X} : Valid h → G.edge (G.observation h 0) x → Valid (x :: h)

/-- Coordinate `j` is the observation of age `j`. -/
def block (h : List X) : Fin (D + 1) → X := fun j => G.observation h j

def shift (b : Fin (D + 1) → X) (x : X) : Fin (D + 1) → X :=
  Fin.cases x (fun j => b j.castSucc)

theorem block_cons (h : List X) (x : X) : G.block D (x :: h) = shift D (G.block D h) x := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl

/-- The finite state space contains exactly the padded blocks that can occur. -/
abbrev BlockState := {b : Fin (D + 1) → X // ∃ h, G.Valid h ∧ G.block D h = b}

instance [Finite X] : Finite (G.BlockState D) := by
  classical
  let _ := Fintype.ofFinite X
  exact Finite.of_injective Subtype.val Subtype.val_injective

def initialState : G.BlockState D := ⟨G.block D [], ⟨[], .initial, rfl⟩⟩

/-- On disabled inputs the total update remains in its current state. -/
noncomputable def update (s : G.BlockState D) (x : X) : G.BlockState D := by
  classical
  by_cases e : G.edge (s.val 0) x
  · refine ⟨shift D s.val x, ?_⟩
    obtain ⟨h, hv, hb⟩ := s.property
    refine ⟨x :: h, .step hv ?_, ?_⟩
    · simpa [block, ← hb] using e
    · rw [G.block_cons, hb]
  · exact s

/-- Run events from oldest to newest; the list itself is newest first. -/
noncomputable def runBlock (G : System X) (D : ℕ) : List X → G.BlockState D
  | [] => G.initialState D
  | x :: h => G.update D (runBlock G D h) x

theorem runBlock_eq (h : List X) (hv : G.Valid h) : (G.runBlock D h).val = G.block D h := by
  induction hv with
  | initial => rfl
  | @step h x hv edge ih =>
    have edge' : G.edge ((G.runBlock D h).val 0) x := by simpa [ih, block] using edge
    change (G.update D (G.runBlock D h) x).val = _
    classical
    unfold update
    rw [dite_eq_left edge']
    exact (congrArg (fun b => shift D b x) ih).trans (G.block_cons D h x).symm

/-- Repeating the initial observation before a history preserves validity. -/
theorem valid_pad (h : List X) (hv : G.Valid h) (n : ℕ) : G.Valid (h ++ List.replicate n G.initial) := by
  induction hv with
  | initial =>
    simp only [List.nil_append]
    induction n with
    | zero => exact .initial
    | succ n ih =>
      apply Valid.step ih
      cases n with
      | zero => exact G.initial_loop
      | succ n => exact G.initial_loop
  | @step h x hv edge ih =>
    simp only [List.cons_append]
    apply Valid.step ih
    cases h with
    | nil =>
      cases n with
      | zero => exact edge
      | succ n => exact edge
    | cons y ys => exact edge

theorem observation_pad (h : List X) (n j : ℕ) :
    G.observation (h ++ List.replicate n G.initial) j = G.observation h j := by
  induction h generalizing j with
  | nil =>
    induction n generalizing j with
    | zero => rfl
    | succ n ih =>
      cases j with
      | zero => rfl
      | succ j => simpa only [List.nil_append, List.replicate_succ, observation] using ih j
  | cons x h ih =>
    cases j with
    | zero => rfl
    | succ j => simpa [observation] using ih j

theorem block_pad (h : List X) (n : ℕ) :
    G.block D (h ++ List.replicate n G.initial) = G.block D h := by
  funext j
  exact G.observation_pad h n j

/-- Every reachable padded block also occurs at a time when all its ages are legal. -/
theorem block_has_long_history (s : G.BlockState D) :
    ∃ h, G.Valid h ∧ D ≤ h.length ∧ G.block D h = s.val := by
  obtain ⟨h, hv, hb⟩ := s.property
  refine ⟨h ++ List.replicate D G.initial, G.valid_pad h hv D, ?_, ?_⟩
  · simp
  · rw [G.block_pad, hb]

/-- A competing causal machine processes newest-first lists recursively. -/
structure Machine (D : ℕ) (X : Type u) (S : Type v) where
  initial : S
  step : S → X → S
  read : S → Fin (D + 1) → X

namespace Machine

variable {D : ℕ} {S : Type v} (M : Machine D X S)

def run (M : Machine D X S) : List X → S
  | [] => M.initial
  | x :: h => M.step (run M h) x

/-- Queries are required only when the age does not exceed elapsed events. -/
def Exact (M : Machine D X S) (G : System X) : Prop := ∀ h, G.Valid h → ∀ j : Fin (D + 1), j.val ≤ h.length →
  M.read (M.run h) j = G.observation h j

/-- Two long histories in the same machine state must have the same block. -/
theorem same_state_same_block (exact : M.Exact G) {h k : List X}
    (hh : G.Valid h) (hk : G.Valid k) (lh : D ≤ h.length) (lk : D ≤ k.length)
    (same : M.run h = M.run k) : G.block D h = G.block D k := by
  funext j
  have jh : j.val ≤ h.length := (Nat.le_of_lt_succ j.isLt).trans lh
  have jk : j.val ≤ k.length := (Nat.le_of_lt_succ j.isLt).trans lk
  change G.observation h j = G.observation k j
  rw [← exact h hh j jh, ← exact k hk j jk, same]

/-- Choosing a sufficiently long witness gives an injection into any exact machine's states. -/
noncomputable def stateOfBlock (s : G.BlockState D) : S :=
  M.run (Classical.choose (G.block_has_long_history D s))

theorem stateOfBlock_injective (exact : M.Exact G) : Function.Injective (M.stateOfBlock G) := by
  intro a b same
  let ha := Classical.choose (G.block_has_long_history D a)
  let hb := Classical.choose (G.block_has_long_history D b)
  have pa := Classical.choose_spec (G.block_has_long_history D a)
  have pb := Classical.choose_spec (G.block_has_long_history D b)
  apply Subtype.ext
  calc
    a.val = G.block D ha := pa.2.2.symm
    _ = G.block D hb := M.same_state_same_block G exact pa.1 pb.1 pa.2.1 pb.2.1 same
    _ = b.val := pb.2.2

theorem card_lower_bound [Fintype X] [Fintype S] (exact : M.Exact G) :
    letI : Fintype (G.BlockState D) := Fintype.ofFinite _
    Fintype.card (G.BlockState D) ≤ Fintype.card S := by
  classical
  exact @Fintype.card_le_of_injective _ _ (Fintype.ofFinite _) _ _ (M.stateOfBlock_injective G exact)

end Machine

/-- The reachable-block machine attains the lower bound, with a total update. -/
noncomputable def blockMachine : Machine D X (G.BlockState D) where
  initial := G.initialState D
  step := G.update D
  read := fun s j => s.val j

theorem blockMachine_run (h : List X) : (G.blockMachine D).run h = G.runBlock D h := by
  induction h with
  | nil => rfl
  | cons x h ih =>
    change G.update D ((G.blockMachine D).run h) x = G.update D (G.runBlock D h) x
    rw [ih]

theorem blockMachine_exact : (G.blockMachine D).Exact G := by
  intro h valid j _
  change ((G.blockMachine D).run h).val j = G.observation h j
  rw [G.blockMachine_run, G.runBlock_eq D h valid]
  rfl

theorem blockMachine_all_reachable (s : G.BlockState D) :
    ∃ h, G.Valid h ∧ (G.blockMachine D).run h = s := by
  obtain ⟨h, valid, eq⟩ := s.property
  refine ⟨h, valid, ?_⟩
  apply Subtype.ext
  rw [G.blockMachine_run, G.runBlock_eq D h valid, eq]

/-- Among finite deterministic machines the exact minimum number of states is the
    number of realizable padded observation blocks. -/
theorem exact_minimum [Fintype X] :
    (G.blockMachine D).Exact G ∧
    ∀ (S : Type u) [Fintype S] (M : Machine D X S), M.Exact G →
      letI : Fintype (G.BlockState D) := Fintype.ofFinite _
      Fintype.card (G.BlockState D) ≤ Fintype.card S := by
  refine ⟨G.blockMachine_exact D, ?_⟩
  intro S _ M h
  exact M.card_lower_bound G h

end System

namespace AbsorbingExample

/-- Both symbols are accessible: false may remain false or move to true, and
    true is absorbing. The public initial observation is false. -/
def graph : System Bool where
  initial := false
  edge a b := a = false ∨ b = true
  initial_loop := Or.inl rfl

theorem reachable_true : graph.Valid [true] := by
  apply System.Valid.step System.Valid.initial
  exact Or.inl rfl

theorem adjacent (h : List Bool) (valid : graph.Valid h) :
    graph.edge (graph.observation h 1) (graph.observation h 0) := by
  cases valid with
  | initial => exact graph.initial_loop
  | step _ edge => exact edge

theorem all_vertices_accessible (x : Bool) :
    ∃ h, graph.Valid h ∧ graph.observation h 0 = x := by
  cases x with
  | false => exact ⟨[], .initial, rfl⟩
  | true => exact ⟨[true], reachable_true, rfl⟩

/-- In this accessible graph, exactly the directed one-edge paths are realizable. -/
theorem realizable_iff_path (b : Fin 2 → Bool) :
    (∃ h, graph.Valid h ∧ graph.block 1 h = b) ↔ graph.edge (b 1) (b 0) := by
  constructor
  · rintro ⟨h, valid, rfl⟩
    exact adjacent h valid
  · intro legal
    cases h0 : b 0 <;> cases h1 : b 1
    · refine ⟨[], .initial, ?_⟩
      funext j
      fin_cases j <;> simp_all [System.block, System.observation, graph]
    · simp [graph, h0, h1] at legal
    · refine ⟨[true], reachable_true, ?_⟩
      funext j
      fin_cases j <;> simp_all [System.block, System.observation, graph]
    · refine ⟨[true, true], ?_, ?_⟩
      · apply System.Valid.step reachable_true
        exact Or.inr rfl
      · funext j
        fin_cases j <;> simp_all [System.block, System.observation, graph]

def zeroState : graph.BlockState 1 := ⟨graph.block 1 [], ⟨[], .initial, rfl⟩⟩
def oneState : graph.BlockState 1 := ⟨graph.block 1 [true], ⟨[true], reachable_true, rfl⟩⟩
def twoState : graph.BlockState 1 := ⟨graph.block 1 [true, true], by
  refine ⟨[true, true], ?_, rfl⟩
  apply System.Valid.step reachable_true
  exact Or.inr rfl⟩

def encode (s : graph.BlockState 1) : Fin 3 :=
  if s.val 0 then if s.val 1 then 2 else 1 else 0

def decode : Fin 3 → graph.BlockState 1 :=
  Fin.cases zeroState (Fin.cases oneState (fun _ => twoState))

theorem decode_encode (s : graph.BlockState 1) : decode (encode s) = s := by
  have legal : graph.edge (s.val 1) (s.val 0) := by
    obtain ⟨h, valid, same⟩ := s.property
    rw [← same]
    exact adjacent h valid
  apply Subtype.ext
  funext j
  fin_cases j <;> cases h0 : s.val 0 <;> cases h1 : s.val 1 <;>
    simp_all [encode, decode, zeroState, oneState, twoState, graph, System.block, System.observation]
  all_goals rfl

theorem encode_decode (i : Fin 3) : encode (decode i) = i := by
  fin_cases i <;> rfl

def equiv : graph.BlockState 1 ≃ Fin 3 where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

/-- The language has exactly three length-two windows, rather than all four
    windows of the unrestricted two-symbol alphabet. -/
theorem exact_three_states :
    letI : Fintype (graph.BlockState 1) := Fintype.ofFinite _
    Fintype.card (graph.BlockState 1) = 3 := by
  classical
  calc
    @Fintype.card (graph.BlockState 1) (Fintype.ofFinite _) = Fintype.card (Fin 3) :=
      @Fintype.card_congr _ _ (Fintype.ofFinite _) _ equiv
    _ = 3 := Fintype.card_fin 3

theorem unrestricted_two_symbol_blocks : Fintype.card (Fin 2 → Bool) = 4 := by
  decide

theorem strict_savings :
    letI : Fintype (graph.BlockState 1) := Fintype.ofFinite _
    Fintype.card (graph.BlockState 1) < Fintype.card (Fin 2 → Bool) := by
  classical
  rw [exact_three_states]
  decide

end AbsorbingExample

end CausalMemory.ObservableWindow
