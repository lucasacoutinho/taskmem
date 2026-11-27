import TaskMemManuscript.SimplexRank
import TaskMemManuscript.RiskNumerics

namespace ArithmeticChecks
open TaskMemManuscript.SimplexRank TaskMemManuscript.RiskNumerics

private def natArray (xs : List ℕ) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def rationalArray (q : ℚ) : String := s!"[{q.num},{q.den}]"

private def compositionRow (total parts r : ℕ) : IO Unit := do
  let k := parts - 1
  let count := (total + k).choose k
  if h : r < count then
    let c := unrank total k ⟨r, h⟩
    IO.println s!"[\"composition\",{total},{parts},{r},{count},{rank total k c},{natArray (toList total k c)}]"
  else
    throw <| IO.userError s!"rank {r} outside class {total}/{parts}"

private def rootCases : List (ℕ × ℕ) :=
  [(0, 1), (0, 17), (1, 1), (1, 4), (4, 9), (2, 3), (2, 1),
   (999999, 1000000), (1000001, 1000000),
   (1, 2^80), (2, 2^80), (3, 2^80), (4, 2^80),
   ((2^40 - 1)^2, 2^80), ((2^40 - 1)^2 + 1, 2^80),
   ((2^40 + 1)^2 - 1, 2^80), ((2^40 + 1)^2, 2^80),
   (123456789, 987654321)]

private def logCases : List (ℕ × ℕ) :=
  [(1, 1), (2, 2), (3, 2), (4, 3), (2, 1), (3, 1), (4, 1),
   (7, 2), (8, 1), (15, 2), (16, 1), (31, 2),
   (1023, 256), (1024, 256), (1025, 256),
   (1099511627775, 1), (1099511627776, 1), (1099511627777, 1),
   (1000000001, 999999937)]

private def main : IO Unit := do
  for total in List.range 9 do
    for k in List.range 5 do
      for r in List.range ((total + k).choose k) do
        compositionRow total (k + 1) r
  compositionRow 1000 6 123456789
  for (n, d) in rootCases do
    IO.println s!"[\"root\",{n},{d},{rationalArray (riskRootUpper n d)}]"
  for (n, d) in logCases do
    if n < d then throw <| IO.userError "logarithm case outside q >= 1"
    IO.println s!"[\"log\",{n},{d},{rationalArray (riskLogUpper n d)}]"

end ArithmeticChecks

def main : IO Unit := ArithmeticChecks.main
