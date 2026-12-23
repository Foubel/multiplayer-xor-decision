import SizeExtract

/-! Executed regression checks for certificates and exact probabilities.
The large dimension bound is never evaluated. -/

namespace ExtractExamples
open XG XG.Wire XG.Size

def diagonal : Raw := (2,2,2,[[0,1],[0,1]],[false,true])
def square : Raw := (2,4,2,[[0,0,1,1],[0,1,0,1]],[false,false,false,true])
def signed : Raw := (1,1,1,[[0]],[true])
def diagonalModel : Model :=
  (2, [[[0,1],[0,1]],[[0,1],[1,0]]],
    [([0,0],none),([0,1],none),([1,0],some false),([1,1],some true)])
def squareWord : Word := [(0,false),(1,true),(3,false),(2,true)]

def ghz : Raw :=
  (3,4,2,[[0,0,1,1],[0,1,0,1],[0,1,1,0]],[false,true,true,true])

/-- Fixed, independently specified GHZ example. The local switches are
reflections on Z/4. The state is supported on even coordinate sums. -/
def ghzModel : Model :=
  (4, List.replicate 3 [[0,3,2,1],[1,0,3,2]],
   (tuples 4 3).map fun v =>
     (v, if v.sum % 2 == 0 then some (v.sum % 4 == 2) else none))

def positives : List (Raw × ℕ) :=
  [(signed,2), (diagonal,2), ((0,0,0,[],[]),1), ((0,1,0,[],[false]),1),
   ((2,0,0,[[],[]],[]),1), ((8,1,1,List.replicate 8 [0],[false]),1),
   ((3,4,2,ghz.2.2.2.1,[false,true,true,false]),2),
   ((4,3,3,List.replicate 4 [0,1,2],[true,false,true]),2),
   ((6,3,3,List.replicate 6 [0,1,2],[false,true,false]),2)]
def negatives : List (Raw × ℕ) :=
  [(square,4), ((0,1,0,[],[true]),1), ((1,2,1,[[0,0]],[true,false]),2),
   ((4,4,2,[[0,0,1,1],[0,1,0,1],[0,0,1,1],[0,1,0,1]],[false,true,true,true]),4)]
def malformedInputs : List Raw :=
  [(1,1,0,[[0]],[false]), (1,1,1,[[1]],[false]), (1,1,1,[[0]],[]), (1,1,1,[[]],[true])]

def check : IO Unit := do
  for (r,d) in positives do
    let (some w,none) := report r | throw (IO.userError s!"missing positive {r}")
    unless decide (Positive r w) && w.1 == d && mass r w > 0 do
      throw (IO.userError s!"invalid positive certificate {w}")
  for (r,n) in negatives do
    let (none,some l) := report r | throw (IO.userError s!"missing negative {r}")
    unless decide (Negative r l) && l.length == n do
      throw (IO.userError s!"invalid refutation {l}")
  for r in malformedInputs do
    unless report r == (none,none) do
      throw (IO.userError s!"malformed input accepted {r}")
  let some w := extract diagonal | throw (IO.userError "missing diagonal model")
  unless w == diagonalModel && refutation square == some squareWord do
    throw (IO.userError "certificate ordering changed")
  unless mass diagonal w == 2 && denominator diagonal w == 32 &&
      amplitude w [1,0] == 1 && amplitude w [1,1] == -1 &&
      permEntry w 1 1 0 1 == 1 && projectEntry w 1 1 true 0 1 == -1 do
    throw (IO.userError "incorrect integer coefficient")
  for j in List.finRange diagonal.2.1 do
    for a in [false,true] do
      for b in [false,true] do
        let actual := probability diagonal w j (fun i => if i.val == 0 then a else b)
        let expected : ℚ := if (!a && b == sign diagonal j) then 1 else 0
        unless actual == expected do
          throw (IO.userError s!"probability for {(j.val,a,b)} is {actual}")
  unless decide (Positive ghz ghzModel) && mass ghz ghzModel == 32 do
    throw (IO.userError "invalid explicit GHZ model")
  for j in List.finRange ghz.2.1 do
    for a in [false,true] do
      for b in [false,true] do
        for c in [false,true] do
          let actual := probability ghz ghzModel j (fun i => [a,b,c].getD i.val false)
          let expected : ℚ := if ((a ^^ b ^^ c) == sign ghz j) then 1/4 else 0
          unless actual == expected do
            throw (IO.userError s!"GHZ probability for {(j.val,a,b,c)} is {actual}")
  IO.println s!"Checked {positives.length} extracted models, {negatives.length} refutations, {malformedInputs.length} malformed inputs, 8 exact diagonal probabilities and 32 exact GHZ probabilities."
  IO.println s!"Diagonal model = {w}"
  IO.println s!"Square refutation = {squareWord}"

#eval check
end ExtractExamples

