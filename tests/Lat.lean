import LatRun

/-! Executable regressions for the membership problem itself.
The dual output gives a new game, not a purported numerical solution. -/
namespace LatRegression
open XG
open Lat.Query

def test {k m n : ℕ} (q : Table k m n) (x : Fin m → ℤ)
    (len : Option ℕ) (modulus : Option ℕ) : IO Unit := do
  let a := input q (represent x)
  let r := query a
  unless r.1.map List.length == len && r.2.map Prod.fst == modulus do
    throw <| IO.userError s!"unexpected minima on {a}, got {r}"
  match r with
  | (some w,none) => unless decide (Accepts a w) do throw <| IO.userError "bad lift"
  | (none,some (d,v)) =>
    unless gives a d v do throw <| IO.userError "bad character"
    let b := retarget a.1 d v
    let some z := Cyclic.Code.extract b | throw <| IO.userError "no model"
    unless decide (Cyclic.Code.Positive b z) do throw <| IO.userError "bad model"
  | _ => throw <| IO.userError "unexpected certificate"
  IO.println s!"{a.2} -> {r}"

def tests : IO Unit := do
  let unit : Table 1 1 1 := fun _ _ => 0
  let repeated : Table 1 2 1 := fun _ _ => 0
  let distinct : Table 1 2 2 := fun _ => id
  test unit (fun _ => 0) (some 0) none
  test unit (fun _ => -1) none (some 2)
  test unit (fun _ => 2) none (some 3)
  test unit (fun _ => -6) none (some 4)
  test repeated (fun j => if j.val == 0 then 1 else -1) (some 2) none
  test distinct (fun j => if j.val == 0 then 1 else -1) none (some 2)
  test (k := 0) (m := 1) (n := 0) (fun i => Fin.elim0 i) (fun _ => -1) (some 1) none
  test (k := 6) (m := 2) (n := 1) (fun _ _ => 0) (fun _ => 0) (some 0) none
  let wrong : Data := ((1,1,1,2,[[0]],[1]),[(1,true)])
  unless query wrong == (none,none) do throw <| IO.userError "malformed word"
  for x in [0,1] do
    let a := input unit (represent (fun _ => x))
    unless queryCode (Encodable.encode a) == query a do throw <| IO.userError "code"

#eval tests
end LatRegression
