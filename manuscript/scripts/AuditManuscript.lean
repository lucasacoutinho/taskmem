import TaskMemManuscript
import Lean.Util.CollectAxioms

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
