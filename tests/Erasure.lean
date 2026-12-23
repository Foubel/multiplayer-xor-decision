import EraseDecision
import EraseTie
#check XG.Marked.Example.attained

/-! A shortest lift for the enlarged alphabet need not retract to a
shortest lift. Also check the separate objective of a shortest relation. -/
namespace ErasureTest
open XG XG.Marked
open XG.LiftRun (Raw)
open XG.Wire (Word)

def sample : Raw :=
  (2,3,3,2,[[1,2,0],[1,1,2]],[(0,true),(2,false),(1,true),(0,false),(2,true),(1,false)])
def forget (v : Word) : Word :=
  v.filterMap fun p => if p.1 = 0 then none else some (p.1-1,p.2)
def hidden : Raw := (1,2,1,3,[[0,0]],[(0,true)])
def visible : Raw := (1,2,2,3,[[1,0]],[(0,true)])
def ab : Raw := (1,2,2,2,[[1,0]],[(1,true)])
def neg : Raw := (1,2,2,2,[[1,0]],[(0,true)])
def empty : Raw := (0,0,1,2,[],[])

#eval show IO Unit from do
  let b := growRaw sample
  let r : Raw := (b.1,b.2.1,b.2.2.1,2,b.2.2.2.2.1,FreeGroup.reduce (LiftRun.source b))
  let some y := LiftRun.solveAny b | throw (IO.userError "raw expanded lift missed")
  unless y.length == 6 && (forget y).length == 4 && decide (Matches sample (forget y)) do
    throw (IO.userError "different optimal expanded solution expected")
  let some g := LiftRun.solveAny r | throw (IO.userError "expanded lift missed")
  let some v := solve sample | throw (IO.userError "short lift missed")
  let u := forget g
  unless decide (LiftRun.Good b g) && g.length == 6 && u.length == 6 && v.length == 4 &&
      decide (Matches sample v) && decide (Matches sample u) do
    throw (IO.userError s!"incorrect minima {g} {u} {v}")
  unless Rep.solve sample == some [] && solve hidden == some [] && solve visible == none &&
      Rep.solve hidden == none && solve ab == some [] && Rep.solve ab == some [(1,true)] &&
      solve neg == none && Rep.solve neg == none && Rep.solve empty == some [] &&
      solve empty == some [] do throw (IO.userError "wrong reply for an exponent query")
  for a in ([(0,1,0,2,[],[]),(1,1,2,1,[[0]],[]),(1,1,1,2,[[1]],[]),
      (1,1,1,2,[[0]],[(1,true)]),(2,1,2,2,[[0]],[])] : List Raw) do
    unless solve a == none && Rep.solve a == none do throw (IO.userError "invalid data accepted")
  unless solveCode (Encodable.encode ab) == some [] &&
      Rep.code (Encodable.encode ab) == some [(1,true)] do
    throw (IO.userError "natural number encoding")
  IO.println s!"Shortest pointed lift {v}. Retraction {u}. Shortest simultaneous relation is empty."
  IO.println "Erasure, empty alphabets, exponent queries, bad inputs and coding passed."

#eval show IO Unit from do
  let A := LiftRun.alphabet 2
  let mut count := 0
  for rs in Size.Enum.rows (Size.Enum.rows [0,1,2] 2) 2 do
    for v in [[],[(0,true)],[(1,false)],[(0,true),(1,false)],[(0,false),(1,false)],
          [(0,true),(1,true),(0,false),(1,false)]] do
      let a : Raw := (2,2,3,2,rs,v)
      for d in [0,1,2,3] do
        let z := Size.Enum.rows A d
        let r := z.find? fun s => decide (Matches a s)
        let t := z.find? fun s => decide (IsRepresentative a s)
        unless stage a d == r && Rep.stage a d == t do
          throw (IO.userError s!"pruning discrepancy for {a} at length {d}")
        count := count + 2
  unless count == 3888 do throw (IO.userError "unexpected test count")
  IO.println s!"{count} exact comparisons of pruned and exhaustive stages."

end ErasureTest
