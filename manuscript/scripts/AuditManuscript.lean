import TaskMemManuscript
import Lean.Util.CollectAxioms

-- Check the public theorem at the first horizon beyond the finite cover
-- search, including the lower endpoint of the tolerance band.
open TaskMemManuscript.TagBand in
example : HasMachine (1/4) (13/32) 10 126 ∧ ¬ HasMachine (1/4) (13/32) 10 125 := by
  obtain ⟨witness, minimal⟩ := exact_pairs (r := 1/4) (ε := 13/32) 5 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨witness, fun machine => (by decide : ¬ (126 : ℕ) ≤ 125) (minimal 125 machine)⟩

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`TaskMemManuscript).isPrefixOf modules[idx.toNat]! do continue
    if info.isUnsafe then throwError "Unsafe declaration {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} depends on unexpected axiom {ax}"
      used := used.insert ax
    if info matches .thmInfo _ then count := count + 1
  if count == 0 then throwError "Found no project theorems"
  logInfo m!"Checked project declarations, including {count} theorem declarations. Axioms used: {used.toList}."
