import CycSearch

/-! Regression tests for certificate contents and exact Born numerators.
The two-player state is specified independently of the extractor. -/
namespace CyclicWitness
open XG XG.Cyclic.Code

def one (r t : ℕ) : Raw := (1,1,1,r,[[0]],[t])
def pair : Raw := (2,1,1,3,[[0],[0]],[1])
def entangled : Model :=
  (3, [[[1,2,0]],[[1,2,0]]], [([0,0],some 0),([1,1],some 1),([2,2],some 2)])
def square : Raw := (2,4,2,3,[[0,0,1,1],[0,1,0,1]],[0,0,0,1])

def tests : IO Unit := do
  let a := one 3 1
  let (some w,none) := reportCode (Encodable.encode a) | throw (IO.userError "missing model")
  unless extractCode (Encodable.encode a) == some w && w.1 == 3 &&
      marks a w == [([0],0),([1],1),([2],2)] && mass a w == 3 do
    throw (IO.userError "incorrect ternary state")
  letI : NeZero (modulus (one 3 1)) := ⟨by decide⟩
  unless Phase.coeffs (projectEntry (one 3 1) w 0 0 1 0 1) == [0,0,1] do
    throw (IO.userError "wrong Fourier sign or transposed permutation")
  for i in [:3] do
    let expected := if i == 1 then [27,0,0] else [9,9,9]
    unless born a w 0 [i] == some (expected,27) do throw (IO.userError s!"ternary outcome {i}")
  let b := one 6 3
  let some z := extract b | throw (IO.userError "missing composite model")
  unless z.1 == 2 && born b z 0 [3] == some ([72,0,0,0,0,0],72) &&
      born b z 0 [0] == some ([36,0,0,36,0,0],72) do
    throw (IO.userError "incorrect composite phases")
  for i in [:3] do
    for j in [:3] do
      let expected := if (i+j)%3 == 1 then [81,0,0] else [27,27,27]
      unless born pair entangled 0 [i,j] == some (expected,243) do
        throw (IO.userError s!"entangled outcome {(i,j)}")
  let (none,some l) := report square | throw (IO.userError "missing refutation")
  unless l == [(0,false),(1,true),(3,false),(2,true)] && decide (Negative square l) do
    throw (IO.userError "incorrect square refutation")
  let empty : Raw := (0,1,0,3,[],[0])
  let some v := extract empty | throw (IO.userError "missing empty product")
  unless born empty v 0 [] == some ([1,0,0],1) &&
      refutation (0,1,0,3,[],[1]) == some [(0,false)] &&
      (extract (2,0,0,3,[[],[]],[])).isSome do
    throw (IO.userError "incorrect degenerate case")
  for malformed in [one 0 0,one 1 0,one 3 3,(1,1,1,3,[[1]],[1]),(1,1,1,3,[[0]],[])] do
    unless report malformed == (none,none) && born malformed w 0 [1] == none do
      throw (IO.userError s!"accepted invalid input {malformed}")
  for (j,u) in [(1,[1]),(0,[]),(0,[1,1]),(0,[3])] do
    unless born a w j u == none do throw (IO.userError s!"accepted invalid query {(j,u)}")
  unless born a (3,w.2.1,[]) 0 [1] == none do throw (IO.userError "accepted zero state")
  IO.println "Cyclic witnesses passed, including 15 exact Born probabilities and invalid queries"

#eval tests
end CyclicWitness
