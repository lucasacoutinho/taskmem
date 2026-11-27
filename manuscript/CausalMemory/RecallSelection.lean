import Std

namespace CausalMemory.RecallSelection

inductive Mode where
  | hybrid | lexical | metric
  deriving Repr, DecidableEq

/-- Number of budgeted recalls that missed their labelled source for each mode. -/
structure Misses where
  hybrid : Nat
  lexical : Nat
  metric : Nat

def loss (r : Misses) : Mode → Nat
  | .hybrid => r.hybrid
  | .lexical => r.lexical
  | .metric => r.metric

/-- Resolve ties in declaration order, including the cold start at zero. -/
def choose (r : Misses) : Mode :=
  if r.hybrid ≤ r.lexical ∧ r.hybrid ≤ r.metric then .hybrid
  else if r.lexical ≤ r.metric then .lexical
  else .metric

theorem choose_minimizes (r : Misses) (other : Mode) :
    loss r (choose r) ≤ loss r other := by
  unfold choose
  split
  · cases other <;> simp only [loss] <;> omega
  · split <;> cases other <;> simp only [loss] <;> omega

end CausalMemory.RecallSelection
