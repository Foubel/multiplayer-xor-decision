import LiftAny

/-! CLI for the all-depth decision on a table and a signed word.
Rows and column indices are zero-based. The sign is mandatory even
for index zero. Parsing and printing are outside the kernel proof. -/
namespace DemoLift
open XG XG.LiftRun

def number (s : String) : Except String Nat :=
  match s.toNat? with
  | none => .error s!"invalid nonnegative number {s}"
  | some i => .ok i

def letter (s : String) : Except String (ℕ × Bool) :=
  match s.toList with
  | '+' :: ds => do return (← number (String.ofList ds),true)
  | '-' :: ds => do return (← number (String.ofList ds),false)
  | _ => .error "a signed column must start with + or -"

def row {α : Type} (f : String → Except String α) (s : String) : Except String (List α) :=
  if s.isEmpty then .ok [] else (s.splitOn ",").mapM f

def parse : List String → Except String Raw
  | k::m::n::t::w::rs => do
    let a : Raw := (← number k,← number m,← number n,← number t,← rs.mapM (row number),← row letter w)
    if OK a then .ok a else .error "invalid shape, depth, letter or question"
  | _ => .error "arguments: k m n depth signed_word row1 ... rowK"

def signed (p : ℕ × Bool) : String := (if p.2 then "+" else "-") ++ toString p.1

def display (a : Raw) : IO UInt32 := do
  IO.println (if test a then "sufficient depth test passed" else "sufficient depth test failed")
  match solveAny a with
  | some v =>
    unless decide (Good a v) do
      IO.eprintln "unexpected invalid lift"
      return 3
    IO.println "YES"
    IO.println s!"shortest lift length {v.length}"
    IO.println (if v.isEmpty then "identity" else String.intercalate "," (v.map signed))
    return 0
  | none =>
    IO.println "NO"
    return 0
end DemoLift

def main (args : List String) : IO UInt32 := do
  match DemoLift.parse args with
  | .error msg => IO.eprintln msg; return 2
  | .ok r => return ← DemoLift.display r
