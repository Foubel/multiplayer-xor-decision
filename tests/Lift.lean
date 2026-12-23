import LiftRun

/-! Simultaneous projections, nontrivial lifts in depths two and three,
and a lift outside the promise of the total wrapper. -/
namespace LiftTests
open XG XG.LiftRun

def q : Table 2 4 2 := fun i e =>
  if i.val = 0 then if e.val < 2 then 0 else 1
  else if e.val % 2 = 0 then 1 else 0

def w : Letters 4 := [(0,true),(1,true),(0,false),(3,false),(0,false),(2,true)]
def v : Letters 4 := [(0,true),(1,true),(0,false),(3,false),(1,false),(3,true)]

theorem promised : deepWord q (Grid.bound 2 2) (FreeGroup.mk w) := by
  apply (test_spec q 2 w le_rfl).mp
  decide

def comm (x y : Letters 4) := x ++ y ++ FreeGroup.invRev x ++ FreeGroup.invRev y

def large : Table 32 2 1 := fun _ _ => 0
def cancel : Letters 2 := [(0,true),(1,false)]

theorem large_promised : deepWord large (Grid.bound 32 2) (FreeGroup.mk cancel) := by
  apply exact_deep
  intro i
  rw [FreeGroup.map.mk]
  change FreeGroup.of (0 : Fin 1) * (FreeGroup.of (0 : Fin 1))⁻¹ = 1
  exact mul_inv_cancel _

def tests : IO Unit := do
  let a := pack q 2 w
  unless !depth 2 (w.map Wire.erase) && stage a 4 == none && stage a 5 == none &&
      run q 2 w le_rfl promised == v && checked q 2 w == some v &&
      solve a == some (v.map Wire.erase) do
    throw (IO.userError "wrong simultaneous lift")
  let c := comm [(0,true)] [(3,true)]
  let d := comm c [(0,true)]
  let u := d ++ [(0,true),(1,false),(3,true),(2,false)]
  unless !depth 3 (u.map Wire.erase) && depth 3 (d.map Wire.erase) &&
      !depth 4 (d.map Wire.erase) && checked q 3 u == some d do
    throw (IO.userError "incorrect iterated commutator")
  let outside := pack (fun (_ : Fin 3) (e : Fin 4) => e) 2 c
  unless Cut.bound 100 3 2 == 8 && threshold outside == 5 && solve outside == none &&
      stage outside 4 == some (c.map Wire.erase) do
    throw (IO.userError "incorrect domain of the promise test")
  unless run large 2 cancel le_rfl large_promised == [] &&
      checked large 2 cancel == some [] &&
      checked large 100000000 [(0,true)] == none do
    throw (IO.userError "large threshold or empty lift")
  let empty : Raw := (0,1,0,2,[],[(0,true)])
  unless solveCode (Encodable.encode empty) == some [] &&
      solve (2,0,0,2,[[],[]],[]) == some [] do
    throw (IO.userError "coded input or empty alphabet")
  for bad in [(1,1,1,1,[[0]],[]),(1,1,1,2,[[0]],[(1,true)]),
      (1,1,1,2,[[1]],[]),(1,1,1,2,[],[]),(1,1,1,2,[[]],[])] do
    unless solve bad == none do throw (IO.userError s!"malformed input {bad}")
  IO.println "Lift tests passed, including simultaneous readings, depth 3 and arity 32"

#eval tests
end LiftTests
