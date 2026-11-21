import Lean
import WordPacking

namespace TaskMemBounded

/-- Bit zero is newest; pushing drops the bit beyond the fixed width. -/
def push (payload width : Nat) (bit : Bool) : Nat :=
  ((payload <<< 1) ||| bit.toNat) % 2 ^ width

theorem push_bit_zero (payload width : Nat) (bit : Bool) (h : 0 < width) :
    (push payload width bit).testBit 0 = bit := by
  cases bit <;> simp [push, h]

theorem push_bit_succ (payload width i : Nat) (bit : Bool) (h : i + 1 < width) :
    (push payload width bit).testBit (i + 1) = payload.testBit i := by
  simp [push, Nat.testBit_bool_toNat, h]

theorem push_bit_outside (payload width i : Nat) (bit : Bool) (h : width ≤ i) :
    (push payload width bit).testBit i = false := by
  simp [push, Nat.not_lt_of_ge h]

/-- Numerator of the midpoint of the dyadic cylinder described by a bit
stream, with its oldest unknown tail replaced by one half. -/
def prefixNumerator : Nat → (Nat → Bool) → Nat
  | 0, _ => 1
  | n + 1, bits => prefixNumerator n (fun i => bits (i + 1)) +
      (if bits 0 then 2 ^ (n + 1) else 0)

/-- The executable query reads low bits first. Its denominator is 2^(count+1). -/
def midpointNumerator : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, payload => midpointNumerator n (payload >>> 1) +
      (if payload.testBit 0 then 2 ^ (n + 1) else 0)

theorem midpoint_reads_prefix (count payload : Nat) :
    midpointNumerator count payload = prefixNumerator count (fun i => payload.testBit i) := by
  induction count generalizing payload with
  | zero => rfl
  | succ n ih =>
    simp [midpointNumerator, prefixNumerator, ih, Nat.testBit_shiftRight, Nat.add_comm]

/-- Exact numerator and power of the denominator for rho = p / q.
The second component is q^count; the midpoint denominator is twice it. -/
def rationalPrefix (p q : Nat) : Nat → (Nat → Bool) → Nat × Nat
  | 0, _ => (1, 1)
  | n + 1, bits =>
    let tail := rationalPrefix p q n (fun i => bits (i + 1))
    (p * tail.1 + (if bits 0 then 2 * (q - p) * tail.2 else 0), q * tail.2)

/-- The executable version reads packed bits, including zero padding. -/
def rationalPacked (p q : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1, 1)
  | n + 1, payload =>
    let tail := rationalPacked p q n (payload >>> 1)
    (p * tail.1 + (if payload.testBit 0 then 2 * (q - p) * tail.2 else 0), q * tail.2)

theorem rationalPacked_reads_prefix (p q count payload : Nat) :
    rationalPacked p q count payload =
      rationalPrefix p q count (fun i => payload.testBit i) := by
  induction count generalizing payload with
  | zero => rfl
  | succ n ih =>
    simp [rationalPacked, rationalPrefix, ih, Nat.testBit_shiftRight, Nat.add_comm]

theorem rationalPrefix_power (p q count : Nat) (bits : Nat → Bool) :
    (rationalPrefix p q count bits).2 = q ^ count := by
  induction count generalizing bits with
  | zero => simp [rationalPrefix]
  | succ n ih => simp [rationalPrefix, ih, Nat.pow_succ, Nat.mul_comm]


def parseNat (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => .ok n
  | none => .error "expected a natural number"

private def parseWord (mArg widthArg rankArg : String) : Except String (Nat × Nat × Nat) := do
  let m ← parseNat mArg
  let width ← parseNat widthArg
  let rank ← parseNat rankArg
  if m < 2 || width > 4096 || (width + 1) * (Nat.log2 m + 1) > 12000 then
    throw "invalid word register dimensions"
  if rank >= (m ^ (width + 1) - 1) / (m - 1) then throw "invalid word rank"
  return (m, width, rank)

def run (args : List String) : Except String String := do
  match args with
  | ["word-push", mArg, widthArg, rankArg, symbolArg] =>
    let (m, width, rank) ← parseWord mArg widthArg rankArg
    let symbol ← parseNat symbolArg
    if symbol >= m then throw "invalid word symbol"
    return toString (wordPush m width rank symbol)
  | ["word-read", mArg, widthArg, rankArg, ageArg, countArg] =>
    let (m, width, rank) ← parseWord mArg widthArg rankArg
    let age ← parseNat ageArg
    let count ← parseNat countArg
    if age + count > width then throw "invalid word query"
    return String.intercalate " " ((wordRead m width age count rank).map toString)
  | ["push", p, w, b] =>
    let payload ← parseNat p
    let width ← parseNat w
    let bit ← parseNat b
    if width > 4096 || payload >= 2 ^ width || bit > 1 then
      throw "invalid packed push arguments"
    return toString (push payload width (bit == 1))
  | ["midpoint", p, c] =>
    let payload ← parseNat p
    let count ← parseNat c
    if count > 4096 || payload >= 2 ^ 4096 then
      throw "invalid midpoint arguments"
    return s!"{midpointNumerator count payload} {2 ^ (count + 1)}"
  | ["midpoint-rational", payloadArg, countArg, pArg, qArg, offsetArg] =>
    let payload ← parseNat payloadArg
    let count ← parseNat countArg
    let p ← parseNat pArg
    let q ← parseNat qArg
    let offset ← parseNat offsetArg
    if payload >= 2 ^ 4096 || p == 0 || p >= q || q >= 2 ^ 2048 ||
        offset > 4096 || count > 4096 || count * (Nat.log2 q + 1) > 12000 then
      throw "invalid rational midpoint arguments"
    let result := rationalPacked p q count (payload >>> offset)
    return s!"{result.1} {2 * result.2}"
  | "read" :: payloadArg :: positionArgs =>
    let payload ← parseNat payloadArg
    let positions ← positionArgs.mapM parseNat
    if payload >= 2 ^ 4096 || positions.length > 4096 || positions.any (· > 4095) then
      throw "invalid packed read arguments"
    return String.intercalate " " (positions.map fun i => if payload.testBit i then "1" else "0")
  | _ => throw "unrecognized register command or arguments"

end TaskMemBounded

def main (args : List String) : IO UInt32 := do
  match TaskMemBounded.run args with
  | .ok result =>
    IO.println result
    return 0
  | .error message =>
    IO.eprintln message
    return 1
