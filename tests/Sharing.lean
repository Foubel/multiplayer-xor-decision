import BareStress

/-! Inspect the raw heap including all intermediate aliases. The
program creates trees whose fully expanded values have 2^n leaves. -/
namespace Sharing
open Bits

def check (l : List Bool) : IO Unit := do
  let n := l.length
  let w := 3*n+8
  let r := Bare.execute Bare.Stress.program w l
  if r.work w != (5*n+7)*RAM.dispatch w+38*n+42 || r.events.length != 9*n+13 then
    throw <| IO.userError s!"unexpected traffic at size {n}"
  if r.mem.next != 9*n+15 || r.out != 9*n+12 then
    throw <| IO.userError s!"unexpected allocation at size {n}"
  let mut previous := 0
  for i in [0:n] do
    let addr := 3*n+9+6*i
    match r.mem.read addr with
    | .pair a b =>
      if a != previous || b != previous then
        throw <| IO.userError s!"lost alias at step {i}, size {n}"
    | _ => throw <| IO.userError s!"missing pair at step {i}, size {n}"
    previous := addr
  match r.mem.read (9*n+6), r.cell with
  | .array [last], .array [0] =>
    if last != previous then throw <| IO.userError s!"bad intermediate pointer at size {n}"
  | _, _ => throw <| IO.userError s!"bad array shape at size {n}"

def suite : IO Unit := do
  for n in [0, 1, 2, 3, 5, 10, 16, 24, 32, 64] do
    let l := (List.range n).map (fun i => i%2 == 0)
    check l
    IO.println s!"n={n}, leaves={2^n}, heap slots={9*n+15}, events={9*n+13}"

#eval suite
end Sharing
