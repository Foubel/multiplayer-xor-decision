import CycSearchReport

/-! Human-readable wrapper for the verified cyclic decision and extraction
functions. The text parser and printing are outside the formal proof. -/
namespace DemoCyclic
open XG.Cyclic.Code

def number (s : String) : Except String Nat :=
  match s.toNat? with
  | none => .error s!"not a natural number: {s}"
  | some i => .ok i

def row (s : String) : Except String (List Nat) :=
  if s.isEmpty then .ok [] else (s.splitOn ",").mapM number

def parse : List String → Except String Raw
  | k::m::n::r::t::rs => do
    let a : Raw := (← number k, ← number m, ← number n, ← number r, ← rs.mapM row, ← row t)
    if OK a then .ok a else .error "invalid game shape, modulus, target or question"
  | _ => .error "arguments: k m n r targets row1 ... rowK"

def showCert (a : Raw) : IO UInt32 := do
  match report a with
  | (some w,none) =>
    unless decide (Positive a w) do
      IO.eprintln "unexpected invalid positive certificate"
      return 3
    let ph := (XG.Wire.tuples w.1 a.1).filterMap fun v => (ink a w.2.2 v).map fun z => (v,z)
    IO.println "YES"
    IO.println s!"local dimension {w.1}"
    IO.println s!"permutations {reprStr w.2.1}"
    IO.println s!"phase exponents (mod {modulus a}) {reprStr ph}"
    IO.println s!"squared norm before normalization {ph.length}"
    return 0
  | (none,some l) =>
    unless decide (Negative a l) do
      IO.eprintln "unexpected invalid negative certificate"
      return 3
    IO.println "NO"
    IO.println s!"length {l.length}"
    IO.println s!"signed clauses {reprStr l}"
    return 0
  | _ =>
    IO.eprintln "unexpected search result"
    return 3
end DemoCyclic

def main (args : List String) : IO UInt32 := do
  let cert := args.head? == some "--certificate"
  match DemoCyclic.parse (if cert then args.drop 1 else args) with
  | .error msg => IO.eprintln msg; return 2
  | .ok r =>
    if cert then return ← DemoCyclic.showCert r
    IO.println (if XG.Cyclic.Code.decideRaw r then "YES" else "NO")
    return 0
