import LiftNegative
open XG XG.LiftRun
namespace NegTest
def binary (r : ℕ) : Table 2 2 2 := fun i j =>
  ⟨(r / 2^(2*i.val+j.val)) % 2, Nat.mod_lt _ (by decide)⟩
def oracle (q : Table 2 2 2) (w : Letters 2) : Bool :=
  decide (∃ i x, (w.filter fun u => q i u.1 == x).length % 2 = 1)
def tests : IO Unit := do
  let mut count := 0
  for r in [:16] do
    let q := binary r
    for n in [:5] do
      for w in Size.Enum.rows ([(0,true),(0,false),(1,true),(1,false)] : Letters 2) n do
        let expected := oracle q w
        for t in [2,3] do
          unless negAt q t w 2 == expected do
            throw (IO.userError s!"incorrect C2 obstruction {r} {w} {t}")
          count := count + 1
  IO.println s!"{count} degree-2 tests matched the parity criterion"
#eval tests
end NegTest
