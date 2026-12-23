import CycBinary
import CycSearchReport

/-! Independent comparisons on tiny inputs. The raw decision and the matrix
test have distinct control flows. No large arity threshold is evaluated. -/
namespace CyclicRegression
open XG
open XG.Cyclic

def program (l : List Bool) :=
  ((Compile.program 0).run
    (Compile.width 0 (RatPoly.degree 0) l.length) (Bits.Wire.input l)).num

def check {k m n r : ℕ} [NeZero r] (q : Table k m n) (t : Cyclic.Targets m r) (b : Bool) :
    IO Unit := do
  let data := Code.pack q t
  unless fast q t == b && Code.decideRaw data == b &&
    Code.decideCode (Code.encodeGame q t) == b do
    throw (IO.userError s!"decision mismatch on {data}")
  match Code.report data with
  | (some w,none) =>
    unless b && decide (Code.Positive data w) do
      throw (IO.userError s!"bad positive result on {data}")
  | (none,some l) =>
    unless !b && decide (Code.Negative data l) do
      throw (IO.userError s!"bad negative result on {data}")
  | _ => throw (IO.userError s!"missing result on {data}")

def tests : IO Unit := do
  let conflict : Table 1 2 1 := fun _ _ => 0
  let unary : Table 1 1 1 := fun _ _ => 0
  let vacuous : Table 0 1 1 := fun _ _ => 0
  check (r:=3) unary (fun _ => 1) true
  check (r:=6) unary (fun _ => 3) true
  check (r:=4) conflict (fun i => (i.val : ZMod 4) * 2) false
  check (r:=6) conflict (fun i => (i.val : ZMod 6) * 3) false
  check (r:=3) vacuous (fun _ => 0) true
  check (r:=3) vacuous (fun _ => 1) false
  check (r:=2) conflict (fun i => i) false
  for k in [4,5,6,9,16] do
    let bad : Code.Raw := (k,2,1,6,List.replicate k [0,0],[3,0])
    let good : Code.Raw := (k,2,1,6,List.replicate k [0,0],[0,0])
    unless !Code.decideRaw bad && Code.decideRaw good do
      throw (IO.userError s!"decision mismatch at arity {k}")
  for (l,z) in [([true,true,false,true,true,false,true],0),
                 ([true,true,false,true,true,false,false],1),
                 ([true,true,false,true,true,true,true],0),
                 ([true,true,false,false,true,false,false],0),
                 ([true],0)] do
    unless program l == z do throw (IO.userError s!"wrong cyclic program reply {l}")
  IO.println "7 matrix vs enumeration comparisons, 10 larger arities, 5 full cyclic programs passed"

#eval tests
end CyclicRegression
