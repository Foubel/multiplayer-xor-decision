import LiftAny

/-! Compare both domains, the optimized search, and two independent
finite negative certificates. This test never enumerates group tables
by the very large natural number encoding of a nontrivial product. -/
namespace Unpromised
open XG XG.LiftRun

def c2 : Book.RawGroup := (2,0,[0,1],[[0,1],[1,0]])
def law (x y : ℕ) :=
  ((x + (if x < 4 then y else 4-(y%4))) % 4) + 4*((x/4+y/4)%2)
def els := List.range 8
def d8 : Book.RawGroup :=
  (8,0,[0,3,2,1,4,5,6,7],els.map fun x => els.map (law x))
def dy : Book.Booklet := (d8,[1,4],[els.map fun x => [x], [[0],[2]], [[0]]])
def letters : Letters 2 := [(0,true),(1,true),(0,false),(1,false)]
def id2 : Table 1 2 2 := fun _ e => e
def q : Table 3 3 2 := fun _ j => if j.val = 1 then 1 else 0
def c : Letters 3 := [(0,true),(1,true),(0,false),(1,false)]
def u : Letters 3 := c ++ [(0,true)] ++ FreeGroup.invRev c ++ [(0,false)]
def extra : Letters 3 := [(0,true),(2,false)]

def check : IO Unit := do
  let a := pack id2 3 letters
  unless decide (Book.Test a dy) && !decide (Book.Test a (d8,[1,4],[[[0]],[[0]],[[0]]])) &&
      !decide (Book.Test (pack id2 2 letters) dy) && !negAt id2 3 letters 3 &&
      negAt id2 3 letters 4 do
    throw (IO.userError "wrong nonabelian obstruction")
  let b : Raw := (1,1,1,3,[[0]],[(0,true)])
  unless decide (Book.Test b (c2,[1],[[[0],[1]],[[0]],[[0]]])) &&
      !decide (Book.Test b (c2,[1],[[[0],[1]],[[0]],[[0],[1]]])) &&
      solveAny b == none do throw (IO.userError "wrong abelian obstruction")
  let y := pack q 2 c
  unless solve y == none && solveAny y == some (c.map Wire.erase) do
    throw (IO.userError "depth-two promise was made necessary")
  let x := pack q 3 (u ++ extra)
  let some z := solveAny x | throw (IO.userError "missed a depth-three lift")
  unless solve x == none && decide (Good x z) && z == (Race.liftWord x).getD [] &&
      !(FreeGroup.reduce z).isEmpty && !depth 3 (source x) do
    throw (IO.userError "bad general lift")
  let e : Raw := (0,1,0,2,[],[(0,true)])
  unless anyCode (Encodable.encode e) == some [] && solveAny (0,0,0,2,[],[]) == some [] &&
      solveAny (0,1,1,1,[],[]) == none && solveAny (1,0,1,3,[[]],[(0,false)]) == none do
    throw (IO.userError "input format")
  IO.println s!"Checked C2, D8, two promise failures with lifts, four boundary cases. Depth-three shortest length {z.length}."
#eval check
end Unpromised
