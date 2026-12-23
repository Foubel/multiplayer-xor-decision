import CostFast
import CostCanonical
open XG XG.RatPoly
namespace PolynomialExamples

def small (b : ℕ) (a : Fin 1 → Fin 1 → ℕ) (y : Fin 1 → ZMod 2) (w : ℕ) : Bool :=
  ((Bits.Kernel.Square.program.run w (Bits.Kernel.Square.encode b a y)).num == 1)

def bad (k : ℕ) (l : List Bool) := !(decide (Parse.valid k l))

def conflict (k : ℕ) : Table k 2 1 := fun _ _ => 0
def splitQ : Table 1 2 2 := fun _ e => e
def mix : Targets 2 := fun i => i
def same : Targets 2 := fun _ => 0

def readCode (k : ℕ) (l : List Bool) :=
  ((Compile.program k).run (Compile.width k (degree k) l.length) (Bits.Wire.input l)).num

def check : IO Unit := do
  for (a,y,e) in [(0,1,false),(0,0,true),(2,1,true),(1,1,true)] do
    let x := small 2 (fun _ _ => a) (fun _ => (y : ℕ)) 8
    if x != e then throw (IO.userError s!"bad kernel on {a} {y}")
  let g := Compile.canonical splitQ mix (by decide)
  if g.wire.length != 12 || bad 1 g.wire then throw (IO.userError "bad shape")
  if !(bad 1 []) || !(bad 1 [true,true]) || !(bad 1 [true,false,true]) then
    throw (IO.userError "accepted invalid input")
  let checkDecision (k : ℕ) (expected : Bool) (t : Targets 2) := do
    let q := conflict k
    if Fast.solve q t != expected || decideXor q t != expected then
      throw (IO.userError s!"disagreement for k = {k}")
  checkDecision 0 false mix
  checkDecision 0 true same
  checkDecision 1 false mix
  checkDecision 1 true same
  if !(Fast.solve splitQ mix) || !(decideXor splitQ mix) then
    throw (IO.userError "positive case rejected")
  if readCode 0 [true,false,true] != 0 || readCode 0 [true,false,false] != 1 ||
      readCode 1 [true,false,false] != 0 then throw (IO.userError "bad P reply")
  IO.println "3 complete programs, 4 modular kernels, 4 wire checks, 5 independent decision comparisons passed"

#eval check
end PolynomialExamples
