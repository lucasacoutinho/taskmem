import TaskMemManuscript.FoldedSampler

open TaskMemManuscript.FoldedSampler

/-- The dense payload convention used by the Rust register. -/
private def payload {m n : ℕ} (s : State m n) : ℕ :=
  match s with
  | .inl b => b.toNat
  | .inr p =>
    let w := ((List.finRange (m+1)).map fun i => (p.2.val i).toNat * 2^i.val).sum
    2 + (n+1)*(w-1) + p.1.val

private def emit (m n : ℕ) : IO Unit := do
  for w in List.range (2^(m+1)) do
    for q in List.finRange (n+1) do
      let s : State m n := pack q fun i => w.testBit i.val
      if q.val = 0 || waitSteps s != 0 then
        let tags := (List.range (m*(n+1)+1)).map fun j => (label s j).toNat
        IO.println <| [m, n, payload s, payload (push false s), payload (push true s)] ++ tags

def main : IO Unit := do
  emit 1 0
  for m in [1, 2, 3, 4, 5, 6] do emit m 1
  emit 1 2
  emit 2 2
