import TaskMemManuscript.FoldedPacking

open TaskMemManuscript.FoldedPacking

private def emit (m n : ℕ) : IO Unit := do
  for p in List.range (count m n) do
    let tags := (List.range (m*(n+1)+1)).map fun j => (tag m n p j).toNat
    IO.println <| [m, n, p, advance m n p [false], advance m n p [true]] ++ tags

def main : IO Unit := do
  emit 1 0
  for m in [1, 2, 3, 4, 5, 6] do emit m 1
  emit 1 2
  emit 2 2
