import SizeExtract

/-! Small command-line wrapper for the verified function. The text parser
is outside the theorem. Input order: k m n bit-string row1 ... rowK. -/
namespace Demo

def number (s : String) : Except String Nat :=
  match s.toNat? with
  | none => .error s!"not a natural number: {s}"
  | some i => .ok i

def row (s : String) : Except String (List Nat) :=
  if s.isEmpty then .ok [] else (s.splitOn ",").mapM number

def bits (s : String) : Except String (List Bool) :=
  s.toList.mapM fun c =>
    match c with
    | '0' => .ok false
    | '1' => .ok true
    | _ => .error "target string must consist of 0 and 1"

def parse : List String → Except String XG.Wire.Raw
  | k::m::n::t::rs => do
    let r : XG.Wire.Raw := (← number k, ← number m, ← number n, ← rs.mapM row, ← bits t)
    if XG.Wire.OK r then .ok r else .error "invalid lengths or question outside alphabet"
  | _ => .error "arguments: k m n targets row1 ... rowK"
end Demo

open XG XG.Wire

def printCertificate (r : Raw) : IO UInt32 := do
  match Size.report r with
  | (some w,none) =>
    unless decide (Positive r w) do
      IO.eprintln "unexpected invalid positive certificate"
      return 3
    IO.println "YES"
    IO.println s!"local dimension {w.1}"
    IO.println s!"permutations {reprStr w.2.1}"
    let v := (tuples w.1 r.1).filterMap fun a =>
      let z := Size.amplitude w a
      if z = 0 then none else some (a,z)
    IO.println s!"signed support {reprStr v}"
    IO.println s!"squared norm before normalization {Size.mass r w}"
    return 0
  | (none,some l) =>
    unless decide (Negative r l) do
      IO.eprintln "unexpected invalid negative certificate"
      return 3
    IO.println "NO"
    IO.println s!"length {l.length}"
    IO.println s!"signed clauses {reprStr l}"
    return 0
  | _ =>
    IO.eprintln "unexpected search result"
    return 3

def main (args : List String) : IO UInt32 := do
  let cert := args.head? == some "--certificate"
  match Demo.parse (if cert then args.drop 1 else args) with
  | .error msg => IO.eprintln msg; return 2
  | .ok r =>
    if cert then return ← printCertificate r
    IO.println (if decideRaw r then "YES" else "NO")
    return 0
