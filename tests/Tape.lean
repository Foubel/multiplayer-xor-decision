import TapeAudit

/-! Regression tests for the physical tape format and the executable stream readers.
The finite transition tables of the existence theorems are not evaluated. -/
namespace TapeTests
open XG Turing

-- Different sizes of the question alphabet may give the same canonical bit string.
example :
    (RatPoly.Compile.canonical (m := 1) (k := 1) (n := 2) (fun _ _ => 1)
      (fun _ => 0) (by decide)).wire =
    (RatPoly.Compile.canonical (m := 1) (k := 1) (n := 3) (fun _ _ => 1)
      (fun _ => 0) (by decide)).wire := by decide
example : XG.Tape.word 1 = XG.Tape.input [] := rfl
example : XG.Tape.word 0 = [XG.Tape.separator] := rfl

def bits (s : String) : List Bool :=
  (s.toList.filter (· != ' ')).map (· == '1')

-- The high bit of n is the sentinel. Positive n in [1, 2^(d+1)) enumerate
-- all strings of length at most d, including those starting with zeroes.
def deindex (n : ℕ) : List Bool :=
  (List.range n.log2).reverse.map fun i => n.testBit i

def readTrack (l : List XG.Tape.Symbol) := l.map fun a =>
  (a.1, match a.2 Turing.PartrecToTM2.K'.main with
    | none => "-"
    | some .bit1 => "1"
    | some .bit0 => "0"
    | some .cons => "S"
    | some .consₗ => "L")

def checkTape : IO Unit := do
  unless Fintype.card XG.Tape.Symbol == 1250 do
    throw (IO.userError "unexpected tape alphabet")
  unless readTrack (XG.Tape.input [false,false]) ==
      [(true,"S"),(false,"1"),(false,"0"),(false,"0")] do
    throw (IO.userError "lost sentinel or zero digit")
  unless readTrack (XG.Tape.word 6) ==
      [(true,"S"),(false,"1"),(false,"1"),(false,"0")] do
    throw (IO.userError "incorrect binary digit order")
  for n in [0,1,2,5,6] do
    unless XG.Tape.answer (ListBlank.mk (XG.Tape.word n)) == (n != 0) do
      throw (IO.userError s!"incorrect answer on natural word {n}")
  for n in [1:256] do
    let l := deindex n
    unless XG.Tape.write l == n && XG.Tape.read n == l &&
        readTrack (XG.Tape.word n) == readTrack (XG.Tape.input l) do
      throw (IO.userError s!"failed tape round trip at {n}")

-- Keep validity and acceptance separate. A contradiction is a valid game.
abbrev Verdict := Bool × Bool

def actual (cyclic : Bool) (l : List Bool) : Verdict :=
  let k := Bits.Wire.count l
  let w := l.drop (k+1)
  if cyclic then (decide (Cyclic.Parse.valid k w), Stream.modBits l)
  else (decide (RatPoly.Parse.valid k w), Stream.xorBits l)

-- Small independent decoder. It uses no project parser, game encoding or solver.
def unary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: l => some (0,l)
  | true :: l => (unary l).map fun (n,t) => (n+1,t)

def number (l : List Bool) := l.foldl (fun n b => 2*n + b.toNat) 0

def reference (cyclic : Bool) (l : List Bool) : Except String Verdict := do
  let some (k,w) := unary l | return (false,false)
  let some (h,v) := unary w | return (false,false)
  let r := if cyclic then number (v.take h) else 2
  if h == 0 || r < 2 then return (false,false)
  let payload := if cyclic then v.drop h else v
  let tWidth := if cyclic then h else 1
  let width := tWidth + k*h
  if payload.isEmpty || payload.length % width != 0 then return (false,false)
  let mut seen : List (List Bool × ℕ) := []
  let mut ok := true
  for i in [:payload.length / width] do
    let block := (payload.drop (i*width)).take width
    let t := number (block.take tWidth)
    if t >= r then return (false,false)
    let q := block.drop tWidth
    -- At arity zero only target zero can be met. Up to two clauses,
    -- different question tuples can be satisfied by changing one local answer.
    if k == 0 && t != 0 then ok := false
    if seen.any (fun (u,b) => u == q && b != t) then ok := false
    seen := (q,t) :: seen
  if k > 1 && seen.length > 2 then throw "outside the small-game reference domain"
  return (true,ok)

def checkShort (cyclic : Bool) (d : ℕ) (counts : ℕ × ℕ × ℕ) : IO Unit := do
  let mut bad := 0
  let mut no := 0
  let mut yes := 0
  for n in [1:2^(d+1)] do
    let l := deindex n
    let want ← IO.ofExcept (reference cyclic l)
    let got := actual cyclic l
    unless got == want do
      throw (IO.userError s!"cyclic={cyclic}, word {l}, expected {want}, got {got}")
    if !got.1 then bad := bad+1
    else if !got.2 then no := no+1
    else yes := yes+1
  unless (bad,no,yes) == counts do
    throw (IO.userError s!"unexpected totals for cyclic={cyclic}, got {(bad,no,yes)}")

def checkPairs : IO Unit := do
  let clause (i : ℕ) := [i.testBit 2, i.testBit 1, i.testBit 0]
  for a in [:8] do
    for b in [:8] do
      let u := clause a ++ clause b
      let x := bits "110 10" ++ u
      let y := bits "110 110 10" ++ u.flatMap (fun bit => [false,bit])
      let ok := a % 4 != b % 4 || a == b
      unless actual false x == (true,ok) && actual true y == (true,ok) do
        throw (IO.userError s!"wrong verdict on two-player clauses {a}, {b}")

def checkExamples : IO Unit := do
  -- Missing delimiters, empty games, truncated blocks, small moduli and bad targets.
  let xs : List (String × Verdict) := [
    ("",false,false), ("111",false,false), ("10 0 00",false,false), ("11110 1110",false,false),
    ("0 10 0",true,true), ("0 10 1",true,false), ("10 110 0 11",true,true),
    ("11110 10 00000",true,true), ("11110 10 10000 00000",true,false),
    ("11110 10 10000 0000",false,false)]
  let ys : List (String × Verdict) := [
    ("",false,false), ("111",false,false), ("0 110 10 00",true,true), ("0 110 10 01",true,false),
    ("10 110 01 0000",false,false), ("10 110 10 0111",true,true),
    ("10 1110 110 000101",true,true), ("10 1110 110 000101 011101",true,false),
    ("10 1110 110 110101",false,false), ("10 1110 110 00010",false,false),
    ("11110 1110 110",false,false), ("11110 1110 110 000000000000000",true,true),
    ("11110 1110 110 000000000000000 011000000000000",true,false)]
  for (cyclic,examples) in [(false,xs),(true,ys)] do
    for (s,want) in examples do
      let l := bits s
      unless (← IO.ofExcept (reference cyclic l)) == want && actual cyclic l == want do
        throw (IO.userError s!"cyclic={cyclic}, failed example '{s}'")
  -- Each of the two players can return their own question. The fifth
  -- clause then gives two different targets for the same pair (1,1).
  let square := bits "110 10 000 101 110 011"
  unless actual false square == (true,true) &&
      actual false (square ++ bits "111") == (true,false) do
    throw (IO.userError "wrong verdict on the two-player XOR table")
  unless Stream.Binary.raw 1 (bits "110 0 11") == (1,1,4,[[3]],[false]) &&
      Stream.Binary.raw 2 (bits "10 000 101 110 011") ==
        (2,4,2,[[0,0,1,1],[0,1,0,1]],[false,true,true,false]) &&
      Stream.Residues.raw 1 (bits "1110 110 000101 011101") == (1,2,8,6,[[5,5]],[0,3]) &&
      Stream.Residues.raw 2 (bits "1110 110 001010011 100111101") ==
        (2,2,8,6,[[2,7],[3,5]],[1,4]) do
    throw (IO.userError "incorrect raw table")
  -- The empty table is legal only for the raw interfaces.
  unless Wire.decideRaw (4,0,1,[[],[],[],[]],[]) &&
      Cyclic.Code.decideRaw (4,0,1,6,[[],[],[],[]],[]) do
    throw (IO.userError "empty raw table rejected")

def check : IO Unit := do
  checkTape
  checkShort false 9 (747,223,53)
  checkShort true 10 (2029,14,4)
  checkPairs
  checkExamples
  IO.println "Tape and stream checks passed (255 round trips, 3070 short strings, 64 game pairs in both formats, boundary cases)."

#eval check
end TapeTests
