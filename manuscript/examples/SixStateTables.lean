import TaskMemManuscript.SixState

namespace SixStateTables
open TaskMemManuscript.SixState

private def rationalString (q : ℚ) : String :=
  if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"

private def states : List State := List.finRange 6
private def transitions : List String := states.map fun s =>
  s!"[{(step s false).val},{(step s true).val}]"
private def readouts : List String := states.map fun s =>
  "[" ++ String.intercalate "," ((List.range 3).map fun age =>
    "\"" ++ rationalString (read s age) ++ "\"") ++ "]"

def main : IO Unit :=
  IO.println <| "{\"start\":" ++ toString (encode []).val ++
    ",\"symbols\":[0,1],\"transitions\":[" ++ String.intercalate "," transitions ++
    "],\"readouts\":[" ++ String.intercalate "," readouts ++ "]}"

end SixStateTables

def main : IO Unit := SixStateTables.main
