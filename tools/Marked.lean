import EraseDecision

/-! CLI for pointed lifting and the pointed exponent lattice.
Question zero is the origin. Pass the total number of symbols, origin included.
Rows and column indices are zero-based. The sign is mandatory even
for index zero. Parsing and printing are outside the kernel proof. -/
namespace DemoMarked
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
    if XG.Marked.Valid a then .ok a else .error "invalid shape, depth, letter or question"
  | _ => .error "arguments: k m n depth signed_word row1 ... rowK"

def signed (p : ℕ × Bool) : String := (if p.2 then "+" else "-") ++ toString p.1

def display (rep : Bool) (a : Raw) : IO UInt32 := do
  if rep && target a != 2 then
    IO.eprintln "the relation command requires depth 2"
    return 2
  match (if rep then Marked.Rep.solve a else Marked.solve a) with
  | some v =>
    unless (if rep then decide (Marked.IsRepresentative a v) else decide (Marked.Matches a v)) do
      IO.eprintln "unexpected invalid witness"
      return 3
    IO.println "YES"
    let label := if rep then "relation" else "lift"
    IO.println s!"shortest {label} length {v.length}"
    IO.println (if v.isEmpty then "identity" else String.intercalate "," (v.map signed))
    return 0
  | none =>
    IO.println "NO"
    return 0

def call (rep : Bool) (args : List String) : IO UInt32 := do
  match parse args with
  | .error msg => IO.eprintln msg; return 2
  | .ok r => return ← display rep r
end DemoMarked

def main : List String → IO UInt32
  | "lift" :: rest => DemoMarked.call false rest
  | "relation" :: rest => DemoMarked.call true rest
  | _ => do
    IO.eprintln "use lift or relation, then k m n depth signed_word row1 ... rowK"
    return 2
