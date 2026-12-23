import XorMain
import WireTable
open XG
namespace Test
def common (k : ℕ) : Table k 2 1 := fun _ _ => 0
def conflict : Targets 2 := fun i => i
def concord : Targets 2 := fun _ => 0
def sample : List Bool :=
  [decideXor (common 2) conflict, decideXor (common 6) concord,
   decideXor (common 0) conflict, decideXor (common 0) concord,
   decideXor (common 1) conflict, decideXor (common 5) concord,
   Wire.solve decideXor (1,1,1,[[1]],[false]),
   Wire.solve decideXor (1,1,1,[[0]],[false])]
#eval sample
#eval (List.range 4).map (fun k => Grid.bound k 2)
end Test
