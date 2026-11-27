import PaperRefinement
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let mut n := 0
  for (name, info) in env.constants.toList do
    if (`TaskMemBounded).isPrefixOf name && (info matches .thmInfo _) then
      for ax in ← collectAxioms name do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "{name} uses unexpected axiom {ax}"
      n := n + 1
  if n == 0 then throwError "Found no register refinement theorems"
  logInfo m!"Audited {n} packed-kernel and refinement theorem declarations."
