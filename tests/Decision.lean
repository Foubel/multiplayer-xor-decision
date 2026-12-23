import XorGeneral
open XG XG.Wire

/-! Executed smoke tests. These computations are not used in any proof. -/
namespace Examples

def examples : List (Raw × Bool) :=
 [((1,1,1,[[0]],[true]), true),
  ((1,2,1,[[0,0]],[false,true]), false),
  ((1,2,2,[[0,1]],[false,true]), true),
  ((2,2,1,[[0,0],[0,0]],[true,false]), false),
  ((0,1,0,[],[true]), false),
  ((0,1,0,[],[false]), true),
  ((0,0,0,[],[]), true),
  ((2,0,0,[[],[]],[]), true),
  ((1,1,0,[[0]],[false]), false),
  ((1,1,1,[[2]],[false]), false),
  ((1,1,1,[[]],[false]), false),
  ((1,1,1,[[0]],[]), false),
  ((1,0,1,[],[]), false),
  ((6,1,1,List.replicate 6 [0],[false]), true),
  ((8,1,1,List.replicate 8 [0],[false]), true)]

def check : IO Unit := do
  for (r, expected) in examples do
    let x := decideRaw r
    if x != expected then throw (IO.userError s!"unexpected result for {r}")
  -- Nested list encodings grow very quickly. Test tiny natural codes.
  for (r, expected) in examples.take 2 do
    let x := decideCode (Encodable.encode r)
    if x != expected then throw (IO.userError s!"unexpected code result for {r}")
  IO.println s!"passed {examples.length} raw and 2 numeric cases"

#eval check
end Examples
