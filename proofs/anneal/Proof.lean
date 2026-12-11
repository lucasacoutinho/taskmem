module
prelude
public import Expected
import Anneal.MirWp
import Anneal.AiPcc

set_option maxRecDepth 4096

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.AiPcc Anneal.AiPcc.AutoProve

private theorem returnsExact_of_execProg {idx fuel : Nat} {args : List Val}
    {expected : TerminalOut}
    (h : execProg (entryProgForBody Captured.program idx) fuel { args := args }
      (fun outcome => outcome = expected)) :
    Spec.returnsExact Captured.program idx args expected := by
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program idx)
      { args := args } fuel (fun outcome => outcome = expected)
      (wpProg_of_execProg h)
  exact ⟨post, terminates, result ▸ returned⟩

private theorem body0_safe : BodyVerified Captured.program 0 Captured.body_0 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body1_safe : BodyVerified Captured.program 1 Captured.body_1 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body2_safe : BodyVerified Captured.program 2 Captured.body_2 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body3_safe : BodyVerified Captured.program 3 Captured.body_3 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body4_safe : BodyVerified Captured.program 4 Captured.body_4 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body5_safe : BodyVerified Captured.program 5 Captured.body_5 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body6_safe : BodyVerified Captured.program 6 Captured.body_6 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body7_safe : BodyVerified Captured.program 7 Captured.body_7 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body8_safe : BodyVerified Captured.program 8 Captured.body_8 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body9_safe : BodyVerified Captured.program 9 Captured.body_9 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body10_safe : BodyVerified Captured.program 10 Captured.body_10 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body11_safe : BodyVerified Captured.program 11 Captured.body_11 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body12_safe : BodyVerified Captured.program 12 Captured.body_12 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body13_safe : BodyVerified Captured.program 13 Captured.body_13 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body14_safe : BodyVerified Captured.program 14 Captured.body_14 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl
private theorem body15_safe : BodyVerified Captured.program 15 Captured.body_15 (fun _ => True) := bodyVerified_of_autoVerifyAcyclic rfl rfl rfl

private theorem allBodiesSafe :
    ∀ (defId : DefId) (body : Body),
      Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body →
        BodyVerified Captured.program defId body (Spec.specs.safety body.identity) := by
  intro defId body hFound
  match defId with
  | 0 => cases hFound; exact body0_safe
  | 1 => cases hFound; exact body1_safe
  | 2 => cases hFound; exact body2_safe
  | 3 => cases hFound; exact body3_safe
  | 4 => cases hFound; exact body4_safe
  | 5 => cases hFound; exact body5_safe
  | 6 => cases hFound; exact body6_safe
  | 7 => cases hFound; exact body7_safe
  | 8 => cases hFound; exact body8_safe
  | 9 => cases hFound; exact body9_safe
  | 10 => cases hFound; exact body10_safe
  | 11 => cases hFound; exact body11_safe
  | 12 => cases hFound; exact body12_safe
  | 13 => cases hFound; exact body13_safe
  | 14 => cases hFound; exact body14_safe
  | 15 => cases hFound; exact body15_safe
  | _ + 16 => cases hFound

-- Body 0 & 1 (`dyadic_aligned_block`, `dyadic_midpoint`)
private theorem proveDyadic0 : Spec.returnsExact Captured.program 0 [Spec.valI64Pos 0, Spec.valI64Pos 0] (Spec.retBool false) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveDyadic1 : Spec.returnsExact Captured.program 0 [Spec.valI64Pos 0, Spec.valI64Pos 1] (Spec.retBool true) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveDyadic2 : Spec.returnsExact Captured.program 0 [Spec.valI64Pos 1, Spec.valI64Pos 2] (Spec.retBool false) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveDyadic3 : Spec.returnsExact Captured.program 0 [Spec.valI64Pos 0, Spec.valI64Pos 2] (Spec.retBool false) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveDyadic4 : Spec.returnsExact Captured.program 0 [Spec.valI64Pos 4, Spec.valI64Pos 7] (Spec.retBool true) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveDyadic5 : Spec.returnsExact Captured.program 0 [Spec.valI64Pos 2, Spec.valI64Pos 5] (Spec.retBool false) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveDyadic6 : Spec.returnsExact Captured.program 0 [Spec.valI64Neg 2, Spec.valI64Neg 1] (Spec.retBool false) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveDyadic7 : Spec.returnsExact Captured.program 0 [Spec.valI64Pos 5, Spec.valI64Pos 4] (Spec.retBool false) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveDyadic8 : Spec.returnsExact Captured.program 0 [Spec.valI64Pos 0, Spec.valI64Pos 9223372036854775807] (Spec.retBool true) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveMid0 : Spec.returnsExact Captured.program 1 [Spec.valI64Pos 0, Spec.valI64Pos 7] (Spec.retI64Pos 3) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveMid1 : Spec.returnsExact Captured.program 1 [Spec.valI64Pos 4, Spec.valI64Pos 7] (Spec.retI64Pos 5) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveMid2 : Spec.returnsExact Captured.program 1 [Spec.valI64Pos 0, Spec.valI64Pos 0] (Spec.retI64Pos 0) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveMid3 : Spec.returnsExact Captured.program 1 [Spec.valI64Pos 9223372036854775805, Spec.valI64Pos 9223372036854775807] (Spec.retI64Pos 9223372036854775806) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveMid4 : Spec.returnsExact Captured.program 1 [Spec.valI64Pos 5, Spec.valI64Pos 3] (Spec.retI64Pos 5) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveMid5 : Spec.returnsExact Captured.program 1 [Spec.valI64Neg 2, Spec.valI64Pos 3] (Spec.retI64Neg 2) := returnsExact_of_execProg (fuel := 256) rfl

private theorem proveDyadic : Spec.dyadicContract Captured.program :=
  ⟨ proveDyadic0, proveDyadic1, proveDyadic2, proveDyadic3, proveDyadic4,
    proveDyadic5, proveDyadic6, proveDyadic7, proveDyadic8,
    proveMid0, proveMid1, proveMid2, proveMid3, proveMid4, proveMid5 ⟩

-- Body 2 (`zoom_span_kind`)
private theorem proveZoom0 : Spec.returnsExact Captured.program 2 [Spec.valI64Neg 1, Spec.valI64Pos 0, Spec.valI64Pos 10, Spec.valBool false] (Spec.retU8 0) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveZoom1 : Spec.returnsExact Captured.program 2 [Spec.valI64Pos 5, Spec.valI64Pos 4, Spec.valI64Pos 10, Spec.valBool false] (Spec.retU8 0) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveZoom2 : Spec.returnsExact Captured.program 2 [Spec.valI64Pos 0, Spec.valI64Pos 11, Spec.valI64Pos 10, Spec.valBool false] (Spec.retU8 0) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveZoom3 : Spec.returnsExact Captured.program 2 [Spec.valI64Pos 3, Spec.valI64Pos 3, Spec.valI64Pos 10, Spec.valBool false] (Spec.retU8 1) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveZoom4 : Spec.returnsExact Captured.program 2 [Spec.valI64Pos 4, Spec.valI64Pos 7, Spec.valI64Pos 10, Spec.valBool true] (Spec.retU8 2) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveZoom5 : Spec.returnsExact Captured.program 2 [Spec.valI64Pos 1, Spec.valI64Pos 3, Spec.valI64Pos 10, Spec.valBool false] (Spec.retU8 3) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveZoom6 : Spec.returnsExact Captured.program 2 [Spec.valI64Pos 1, Spec.valI64Pos 16, Spec.valI64Pos 20, Spec.valBool false] (Spec.retU8 3) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveZoom7 : Spec.returnsExact Captured.program 2 [Spec.valI64Pos 1, Spec.valI64Pos 17, Spec.valI64Pos 20, Spec.valBool false] (Spec.retU8 4) := returnsExact_of_execProg (fuel := 256) rfl

private theorem proveZoom : Spec.zoomContract Captured.program :=
  ⟨ proveZoom0, proveZoom1, proveZoom2, proveZoom3,
    proveZoom4, proveZoom5, proveZoom6, proveZoom7 ⟩

-- Bodies 3, 4, 5, 6 (evidence)
private theorem proveEvidence : Spec.evidenceContract Captured.program :=
  ⟨ returnsExact_of_execProg (fuel := 160) rfl,
    returnsExact_of_execProg (fuel := 160) rfl,
    returnsExact_of_execProg (fuel := 160) rfl,
    returnsExact_of_execProg (fuel := 160) rfl,
    returnsExact_of_execProg (fuel := 160) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl ⟩

-- Bodies 7, 8, 9 (arena geometry)
private theorem proveArenaGeometry : Spec.arenaGeometryContract Captured.program :=
  ⟨ returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 128) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl ⟩

-- Body 10 (`arena_choose_half`): split by `v0` so each sub-lemma stays well within heartbeat limits
private theorem proveArenaHalfFalse :
    ∀ (v1 eq : Bool),
      let outLt : Nat := if !v1 then 0 else 2
      let outGt : Nat := if !v1 then 0 else 2
      let outEq : Nat := if !v1 then 0 else 2
      Spec.returnsExact Captured.program 10 [Spec.valBool false, Spec.valU64 5, Spec.valBool v1, Spec.valU64 6, Spec.valBool eq] (Spec.retU8 outLt) ∧
      Spec.returnsExact Captured.program 10 [Spec.valBool false, Spec.valU64 6, Spec.valBool v1, Spec.valU64 5, Spec.valBool eq] (Spec.retU8 outGt) ∧
      Spec.returnsExact Captured.program 10 [Spec.valBool false, Spec.valU64 5, Spec.valBool v1, Spec.valU64 5, Spec.valBool eq] (Spec.retU8 outEq) := by
  intro v1 eq
  cases v1 <;> cases eq <;>
    exact ⟨returnsExact_of_execProg (fuel := 256) rfl,
           returnsExact_of_execProg (fuel := 256) rfl,
           returnsExact_of_execProg (fuel := 256) rfl⟩

private theorem proveArenaHalfTrueFalse :
    ∀ (eq : Bool),
      Spec.returnsExact Captured.program 10 [Spec.valBool true, Spec.valU64 5, Spec.valBool false, Spec.valU64 6, Spec.valBool eq] (Spec.retU8 1) ∧
      Spec.returnsExact Captured.program 10 [Spec.valBool true, Spec.valU64 6, Spec.valBool false, Spec.valU64 5, Spec.valBool eq] (Spec.retU8 1) ∧
      Spec.returnsExact Captured.program 10 [Spec.valBool true, Spec.valU64 5, Spec.valBool false, Spec.valU64 5, Spec.valBool eq] (Spec.retU8 1) := by
  intro eq
  cases eq <;>
    exact ⟨returnsExact_of_execProg (fuel := 256) rfl,
           returnsExact_of_execProg (fuel := 256) rfl,
           returnsExact_of_execProg (fuel := 256) rfl⟩

private theorem proveArenaHalfTrueTrue :
    ∀ (eq : Bool),
      let outEq : Nat := if eq then 1 else 3
      Spec.returnsExact Captured.program 10 [Spec.valBool true, Spec.valU64 5, Spec.valBool true, Spec.valU64 6, Spec.valBool eq] (Spec.retU8 2) ∧
      Spec.returnsExact Captured.program 10 [Spec.valBool true, Spec.valU64 6, Spec.valBool true, Spec.valU64 5, Spec.valBool eq] (Spec.retU8 1) ∧
      Spec.returnsExact Captured.program 10 [Spec.valBool true, Spec.valU64 5, Spec.valBool true, Spec.valU64 5, Spec.valBool eq] (Spec.retU8 outEq) := by
  intro eq
  cases eq <;>
    exact ⟨returnsExact_of_execProg (fuel := 256) rfl,
           returnsExact_of_execProg (fuel := 256) rfl,
           returnsExact_of_execProg (fuel := 256) rfl⟩

private theorem proveArenaChooseHalf : Spec.arenaChooseHalfContract Captured.program := by
  intro v0 v1 eq
  cases v0 with
  | false => exact proveArenaHalfFalse v1 eq
  | true =>
    cases v1 with
    | false => exact proveArenaHalfTrueFalse eq
    | true => exact proveArenaHalfTrueTrue eq

-- Bodies 11 & 12 (recall policy)
private theorem proveWake0 : Spec.returnsExact Captured.program 11 [Spec.valU64 499, Spec.valBool true, Spec.valBool false] (Spec.retU64 499) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveWake1 : Spec.returnsExact Captured.program 11 [Spec.valU64 500, Spec.valBool true, Spec.valBool false] (Spec.retU64 175) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveWake2 : Spec.returnsExact Captured.program 11 [Spec.valU64 500, Spec.valBool true, Spec.valBool true] (Spec.retU64 174) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveWake3 : Spec.returnsExact Captured.program 11 [Spec.valU64 8000, Spec.valBool true, Spec.valBool false] (Spec.retU64 2800) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveWake4 : Spec.returnsExact Captured.program 11 [Spec.valU64 8000, Spec.valBool false, Spec.valBool true] (Spec.retU64 8000) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveWakeMax : Spec.returnsExact Captured.program 11 [Spec.valU64 18446744073709551615, Spec.valBool true, Spec.valBool false] (Spec.retU64 6456360425798343065) := returnsExact_of_execProg (fuel := 256) rfl

private theorem proveRecallPolicy : Spec.recallPolicyContract Captured.program :=
  ⟨ proveWake0, proveWake1, proveWake2, proveWake3, proveWake4, proveWakeMax,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl ⟩

-- Body 13 (`six_state_step`)
private theorem proveSix00 : Spec.returnsExact Captured.program 13 [Spec.valU8 0, Spec.valU8 0] (Spec.retU8 0) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix01 : Spec.returnsExact Captured.program 13 [Spec.valU8 0, Spec.valU8 1] (Spec.retU8 1) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix10 : Spec.returnsExact Captured.program 13 [Spec.valU8 1, Spec.valU8 0] (Spec.retU8 0) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix11 : Spec.returnsExact Captured.program 13 [Spec.valU8 1, Spec.valU8 1] (Spec.retU8 2) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix20 : Spec.returnsExact Captured.program 13 [Spec.valU8 2, Spec.valU8 0] (Spec.retU8 3) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix21 : Spec.returnsExact Captured.program 13 [Spec.valU8 2, Spec.valU8 1] (Spec.retU8 4) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix30 : Spec.returnsExact Captured.program 13 [Spec.valU8 3, Spec.valU8 0] (Spec.retU8 5) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix31 : Spec.returnsExact Captured.program 13 [Spec.valU8 3, Spec.valU8 1] (Spec.retU8 4) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix40 : Spec.returnsExact Captured.program 13 [Spec.valU8 4, Spec.valU8 0] (Spec.retU8 3) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix41 : Spec.returnsExact Captured.program 13 [Spec.valU8 4, Spec.valU8 1] (Spec.retU8 4) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix50 : Spec.returnsExact Captured.program 13 [Spec.valU8 5, Spec.valU8 0] (Spec.retU8 0) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSix51 : Spec.returnsExact Captured.program 13 [Spec.valU8 5, Spec.valU8 1] (Spec.retU8 1) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSixBadS : Spec.returnsExact Captured.program 13 [Spec.valU8 6, Spec.valU8 0] (Spec.retU8 255) := returnsExact_of_execProg (fuel := 256) rfl
private theorem proveSixBadB : Spec.returnsExact Captured.program 13 [Spec.valU8 0, Spec.valU8 2] (Spec.retU8 255) := returnsExact_of_execProg (fuel := 256) rfl

private theorem proveSixState : Spec.sixStateContract Captured.program :=
  ⟨ proveSix00, proveSix01, proveSix10, proveSix11, proveSix20, proveSix21,
    proveSix30, proveSix31, proveSix40, proveSix41, proveSix50, proveSix51,
    proveSixBadS, proveSixBadB ⟩

-- Bodies 14 & 15 (`align64_valid`, `align64_rounded`)
private theorem proveAlign64 : Spec.align64Contract Captured.program :=
  ⟨ returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 64) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl,
    returnsExact_of_execProg (fuel := 96) rfl ⟩

public theorem verify : Expected.claim :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, allBodiesSafe,
    ⟨proveDyadic, proveZoom, proveEvidence, proveArenaGeometry,
     proveArenaChooseHalf, proveRecallPolicy, proveSixState, proveAlign64⟩⟩

end Proof
