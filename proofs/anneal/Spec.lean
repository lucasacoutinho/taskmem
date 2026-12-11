module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def valBool (b : Bool) : Val := .bool b
def valU8 (n : Nat) : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 n⟩
def valU32 (n : Nat) : Val := .scalar ⟨.i32, false, BitVec.ofNat 128 n⟩
def valU64 (n : Nat) : Val := .scalar ⟨.i64, false, BitVec.ofNat 128 n⟩
def valI64Pos (n : Nat) : Val := .scalar ⟨.i64, true, BitVec.ofNat 128 n⟩
def valI64Neg (k : Nat) : Val := .scalar ⟨.i64, true, BitVec.ofNat 128 (18446744073709551616 - k)⟩

def retBool (b : Bool) : TerminalOut := .returned ⟨valBool b, ⟨[]⟩⟩
def retU8 (n : Nat) : TerminalOut := .returned ⟨valU8 n, ⟨[]⟩⟩
def retU64 (n : Nat) : TerminalOut := .returned ⟨valU64 n, ⟨[]⟩⟩
def retI64Pos (n : Nat) : TerminalOut := .returned ⟨valI64Pos n, ⟨[]⟩⟩
def retI64Neg (k : Nat) : TerminalOut := .returned ⟨valI64Neg k, ⟨[]⟩⟩

/-- Total correctness judgment for a single body invocation returning `expected`. -/
noncomputable def returnsExact (program : Program) (bodyIdx : Nat)
    (args : List Val) (expected : TerminalOut) : Prop :=
  let entry := entryProgForBody program bodyIdx
  let call : Query := { args := args }
  SatisfiesPost entry call (fun outcome => outcome = expected) ∧
    (¬ Diverges entry call) ∧ Behavior entry call expected

/-- Body 0 (`dyadic_aligned_block`) & Body 1 (`dyadic_midpoint`):
complete aligned power-of-two blocks, misaligned/negative/reversed rejections,
and overflow-free midpoint including `i64::MAX`. -/
noncomputable def dyadicContract (program : Program) : Prop :=
  let i64Max : Nat := 9223372036854775807
  returnsExact program 0 [valI64Pos 0, valI64Pos 0] (retBool false) ∧
  returnsExact program 0 [valI64Pos 0, valI64Pos 1] (retBool true) ∧
  returnsExact program 0 [valI64Pos 1, valI64Pos 2] (retBool false) ∧
  returnsExact program 0 [valI64Pos 0, valI64Pos 2] (retBool false) ∧
  returnsExact program 0 [valI64Pos 4, valI64Pos 7] (retBool true) ∧
  returnsExact program 0 [valI64Pos 2, valI64Pos 5] (retBool false) ∧
  returnsExact program 0 [valI64Neg 2, valI64Neg 1] (retBool false) ∧
  returnsExact program 0 [valI64Pos 5, valI64Pos 4] (retBool false) ∧
  returnsExact program 0 [valI64Pos 0, valI64Pos i64Max] (retBool true) ∧
  returnsExact program 1 [valI64Pos 0, valI64Pos 7] (retI64Pos 3) ∧
  returnsExact program 1 [valI64Pos 4, valI64Pos 7] (retI64Pos 5) ∧
  returnsExact program 1 [valI64Pos 0, valI64Pos 0] (retI64Pos 0) ∧
  returnsExact program 1 [valI64Pos (i64Max - 2), valI64Pos i64Max] (retI64Pos (i64Max - 1)) ∧
  returnsExact program 1 [valI64Pos 5, valI64Pos 3] (retI64Pos 5) ∧
  returnsExact program 1 [valI64Neg 2, valI64Pos 3] (retI64Neg 2)

/-- Body 2 (`zoom_span_kind`):
exact classification across invalid bounds, single leaf, aligned dyadic block,
contiguous <= 16-event span, and rejected > 16-event span. -/
noncomputable def zoomContract (program : Program) : Prop :=
  returnsExact program 2 [valI64Neg 1, valI64Pos 0, valI64Pos 10, valBool false] (retU8 0) ∧
  returnsExact program 2 [valI64Pos 5, valI64Pos 4, valI64Pos 10, valBool false] (retU8 0) ∧
  returnsExact program 2 [valI64Pos 0, valI64Pos 11, valI64Pos 10, valBool false] (retU8 0) ∧
  returnsExact program 2 [valI64Pos 3, valI64Pos 3, valI64Pos 10, valBool false] (retU8 1) ∧
  returnsExact program 2 [valI64Pos 4, valI64Pos 7, valI64Pos 10, valBool true] (retU8 2) ∧
  returnsExact program 2 [valI64Pos 1, valI64Pos 3, valI64Pos 10, valBool false] (retU8 3) ∧
  returnsExact program 2 [valI64Pos 1, valI64Pos 16, valI64Pos 20, valBool false] (retU8 3) ∧
  returnsExact program 2 [valI64Pos 1, valI64Pos 17, valI64Pos 20, valBool false] (retU8 4)

/-- Bodies 3, 4, 5, 6 (`revision_pin_status`, `revision_source_limit_valid`,
`read_fact_status`, `read_budget_allowed`):
revision pin priority (`1 > 2 > 3 > 0`), overflow-free source limit guard,
single-key read_fact budget abstention, and 128-read cap. -/
noncomputable def evidenceContract (program : Program) : Prop :=
  let i64Max : Nat := 9223372036854775807
  let i64MinMag : Nat := 9223372036854775808
  let u64Max : Nat := 18446744073709551615
  returnsExact program 3 [valI64Neg 2, valI64Pos 10, valBool true] (retU8 1) ∧
  returnsExact program 3 [valI64Pos 11, valI64Pos 10, valBool true] (retU8 2) ∧
  returnsExact program 3 [valI64Pos 5, valI64Pos 10, valBool true] (retU8 3) ∧
  returnsExact program 3 [valI64Neg 1, valI64Neg 1, valBool false] (retU8 0) ∧
  returnsExact program 3 [valI64Pos 10, valI64Pos 10, valBool false] (retU8 0) ∧
  returnsExact program 4 [valI64Pos 10, valI64Pos 0] (retBool true) ∧
  returnsExact program 4 [valI64Neg 1, valI64Pos i64Max] (retBool true) ∧
  returnsExact program 4 [valI64Neg i64MinMag, valI64Pos 0] (retBool true) ∧
  returnsExact program 4 [valI64Neg i64MinMag, valI64Pos 1] (retBool false) ∧
  returnsExact program 4 [valI64Pos 10, valI64Neg 1] (retBool false) ∧
  returnsExact program 5 [valBool false, valU64 999, valU64 10] (retU8 0) ∧
  returnsExact program 5 [valBool true, valU64 10, valU64 10] (retU8 1) ∧
  returnsExact program 5 [valBool true, valU64 11, valU64 10] (retU8 2) ∧
  returnsExact program 5 [valBool true, valU64 u64Max, valU64 0] (retU8 2) ∧
  returnsExact program 6 [valU64 0] (retBool true) ∧
  returnsExact program 6 [valU64 128] (retBool true) ∧
  returnsExact program 6 [valU64 129] (retBool false) ∧
  returnsExact program 6 [valU64 u64Max] (retBool false)

/-- Bodies 7, 8, 9 (`arena_payload_bytes`, `arena_payload_shape_valid`,
`arena_slot_offset_valid`):
`.tmreg` payload packing bounds, unused high-bit zero enforcement, and
signed 64-bit positional I/O slot offset guard. -/
noncomputable def arenaGeometryContract (program : Program) : Prop :=
  let maxSlot : Nat := 72057594037927935
  let u64Max : Nat := 18446744073709551615
  returnsExact program 7 [valU32 0] (retU8 0) ∧
  returnsExact program 7 [valU32 1] (retU8 1) ∧
  returnsExact program 7 [valU32 8] (retU8 1) ∧
  returnsExact program 7 [valU32 9] (retU8 2) ∧
  returnsExact program 7 [valU32 256] (retU8 32) ∧
  returnsExact program 7 [valU32 257] (retU8 255) ∧
  returnsExact program 8 [valU32 0, valU64 0, valU8 255] (retBool true) ∧
  returnsExact program 8 [valU32 3, valU64 1, valU8 7] (retBool true) ∧
  returnsExact program 8 [valU32 3, valU64 1, valU8 8] (retBool false) ∧
  returnsExact program 8 [valU32 8, valU64 1, valU8 255] (retBool true) ∧
  returnsExact program 8 [valU32 8, valU64 2, valU8 0] (retBool false) ∧
  returnsExact program 8 [valU32 257, valU64 33, valU8 0] (retBool false) ∧
  returnsExact program 9 [valU64 0] (retBool true) ∧
  returnsExact program 9 [valU64 maxSlot] (retBool true) ∧
  returnsExact program 9 [valU64 (maxSlot + 1)] (retBool false) ∧
  returnsExact program 9 [valU64 u64Max] (retBool false)

/-- Body 10 (`arena_choose_half`):
complete characterization over all `(valid0, valid1, equalSlots)` combinations across
`gen0 < gen1`, `gen0 = gen1`, and `gen0 > gen1`, proving crash-safe monotonicity
and fail-closed conflict detection. -/
noncomputable def arenaChooseHalfContract (program : Program) : Prop :=
  ∀ (v0 v1 eq : Bool),
    let outLt : Nat :=
      if !v0 && !v1 then 0 else if v0 && !v1 then 1 else 2
    let outGt : Nat :=
      if !v0 && !v1 then 0 else if v0 then 1 else 2
    let outEq : Nat :=
      if !v0 && !v1 then 0 else if v0 && !v1 then 1 else if !v0 then 2 else if eq then 1 else 3
    returnsExact program 10 [valBool v0, valU64 5, valBool v1, valU64 6, valBool eq] (retU8 outLt) ∧
    returnsExact program 10 [valBool v0, valU64 6, valBool v1, valU64 5, valBool eq] (retU8 outGt) ∧
    returnsExact program 10 [valBool v0, valU64 5, valBool v1, valU64 5, valBool eq] (retU8 outEq)

/-- Bodies 11 & 12 (`wake_priority_cap`, `demand_may_leave_hybrid`):
35% priority reserve above floor 500 without `u64` overflow, and N >= 5 demand floor. -/
noncomputable def recallPolicyContract (program : Program) : Prop :=
  let u64Max : Nat := 18446744073709551615
  returnsExact program 11 [valU64 499, valBool true, valBool false] (retU64 499) ∧
  returnsExact program 11 [valU64 500, valBool true, valBool false] (retU64 175) ∧
  returnsExact program 11 [valU64 500, valBool true, valBool true] (retU64 174) ∧
  returnsExact program 11 [valU64 8000, valBool true, valBool false] (retU64 2800) ∧
  returnsExact program 11 [valU64 8000, valBool false, valBool true] (retU64 8000) ∧
  returnsExact program 11 [valU64 u64Max, valBool true, valBool false] (retU64 6456360425798343065) ∧
  returnsExact program 12 [valU64 0] (retBool false) ∧
  returnsExact program 12 [valU64 4] (retBool false) ∧
  returnsExact program 12 [valU64 5] (retBool true) ∧
  returnsExact program 12 [valU64 32] (retBool true)

/-- Body 13 (`six_state_step`):
complete 12-entry characterization matching `manuscript/TaskMemManuscript/SixState.lean`,
plus fail-closed rejection for out-of-range states and symbols. -/
noncomputable def sixStateContract (program : Program) : Prop :=
  returnsExact program 13 [valU8 0, valU8 0] (retU8 0) ∧
  returnsExact program 13 [valU8 0, valU8 1] (retU8 1) ∧
  returnsExact program 13 [valU8 1, valU8 0] (retU8 0) ∧
  returnsExact program 13 [valU8 1, valU8 1] (retU8 2) ∧
  returnsExact program 13 [valU8 2, valU8 0] (retU8 3) ∧
  returnsExact program 13 [valU8 2, valU8 1] (retU8 4) ∧
  returnsExact program 13 [valU8 3, valU8 0] (retU8 5) ∧
  returnsExact program 13 [valU8 3, valU8 1] (retU8 4) ∧
  returnsExact program 13 [valU8 4, valU8 0] (retU8 3) ∧
  returnsExact program 13 [valU8 4, valU8 1] (retU8 4) ∧
  returnsExact program 13 [valU8 5, valU8 0] (retU8 0) ∧
  returnsExact program 13 [valU8 5, valU8 1] (retU8 1) ∧
  returnsExact program 13 [valU8 6, valU8 0] (retU8 255) ∧
  returnsExact program 13 [valU8 0, valU8 2] (retU8 255)

/-- Bodies 14 & 15 (`align64_valid`, `align64_rounded`):
64-byte alignment rounding and overflow boundary for `.tmidx`. -/
noncomputable def align64Contract (program : Program) : Prop :=
  let u64Max : Nat := 18446744073709551615
  let maxAligned : Nat := 18446744073709551552
  returnsExact program 14 [valU64 0] (retBool true) ∧
  returnsExact program 14 [valU64 maxAligned] (retBool true) ∧
  returnsExact program 14 [valU64 (maxAligned + 1)] (retBool false) ∧
  returnsExact program 14 [valU64 u64Max] (retBool false) ∧
  returnsExact program 15 [valU64 0] (retU64 0) ∧
  returnsExact program 15 [valU64 1] (retU64 64) ∧
  returnsExact program 15 [valU64 64] (retU64 64) ∧
  returnsExact program 15 [valU64 65] (retU64 128) ∧
  returnsExact program 15 [valU64 maxAligned] (retU64 maxAligned) ∧
  returnsExact program 15 [valU64 (maxAligned + 1)] (retU64 0) ∧
  returnsExact program 15 [valU64 u64Max] (retU64 0)

noncomputable def crateProperty (program : Program) : Prop :=
  dyadicContract program ∧
  zoomContract program ∧
  evidenceContract program ∧
  arenaGeometryContract program ∧
  arenaChooseHalfContract program ∧
  recallPolicyContract program ∧
  sixStateContract program ∧
  align64Contract program

/-- Whole-crate Anneal specification for `taskmem-scalar`.
`safety` is unconditionally `True`: every function must be UB-free and terminating
for all valid scalar inputs. -/
noncomputable def specs : Specs where
  safety := fun _ _ => True
  property := crateProperty

end Spec

end
