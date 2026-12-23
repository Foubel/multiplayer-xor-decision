import LatRun

/-! Text wrapper for the two-sided integral membership algorithm.
Text parsing and printing are outside the kernel proof. -/
namespace DemoLattice
open XG.Lat.Query

def number (s : String) : Except String Nat :=
  match s.toNat? with
  | none => .error s!"invalid nonnegative number {s}"
  | some i => .ok i

def signed (s : String) : Except String Int :=
  match s.toInt? with
  | none => .error s!"invalid coordinate {s}"
  | some i => .ok i

def row {α : Type} (f : String → Except String α) (s : String) : Except String (List α) :=
  if s.isEmpty then .ok [] else (s.splitOn ",").mapM f

def parse : List String → Except String Data
  | k::m::n::v::rs => do
    let x ← row signed v
    let m ← number m
    if x.length != m then throw "expected m signed coordinates"
    let l := x.zipIdx |>.flatMap fun (z,i) => List.replicate z.natAbs (i,decide (0 ≤ z))
    let a : Data := ((← number k,m,← number n,2,← rs.mapM (row number),List.replicate m 0),l)
    if OK a then .ok a else .error "invalid game shape or question"
  | _ => .error "arguments: k m n coordinates row1 ... rowK"

def display (a : Data) : IO UInt32 := do
  match query a with
  | (some w,none) =>
    unless decide (Accepts a w) do
      IO.eprintln "unexpected invalid word"
      return 3
    IO.println "YES"
    IO.println s!"shortest word length {w.length}"
    IO.println s!"signed clauses {reprStr w}"
    return 0
  | (none,some (d,v)) =>
    let b := retarget a.1 d v
    let some z := XG.Cyclic.Code.extract b | return 3
    unless (XG.Cyclic.Code.total b a.2 % d != 0) && decide (XG.Cyclic.Code.Positive b z) do
      IO.eprintln "unexpected invalid character"
      return 3
    IO.println "NO"
    IO.println s!"least separating modulus {d}"
    IO.println s!"character {reprStr v}"
    IO.println s!"residue {XG.Cyclic.Code.total b a.2 % d}"
    IO.println s!"separating game witness dimension {z.1}"
    return 0
  | _ =>
    IO.eprintln "missing certificate"
    return 3
end DemoLattice

def main (args : List String) : IO UInt32 := do
  match DemoLattice.parse args with
  | .error msg => IO.eprintln msg; return 2
  | .ok r => return ← DemoLattice.display r
