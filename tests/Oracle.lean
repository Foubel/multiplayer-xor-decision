import LiftRun
namespace LiftOracle
open XG XG.LiftRun

def word : ℕ → ℕ → Wire.Word
  | 0,_ => []
  | n+1,k => ((k%4)/2,decide (k%2=0))::word n (k/4)

def tests : IO Unit := do
  let expected := (← IO.FS.readFile "tools/liftrun-expansion.txt").toList.toArray
  let mut i := 0
  for n in [:7] do
    for k in [:(4^n)] do
      let w := word n k
      let cutoff := expected[i]!.toNat - 48
      for d in [1:6] do
        unless depth d w == decide (d ≤ cutoff) do
          throw (IO.userError s!"Magnus mismatch {d} {w} {cutoff}")
      i := i+1
  IO.println s!"{i*5} raw depth tests passed against truncated integer polynomials"
  let mut batch := 0
  for row1 in [[0,0],[0,1],[1,0],[1,1]] do
    for row2 in [[0,0],[0,1],[1,0],[1,1]] do
      for t in [2,3] do
        for n in [:4] do
          for k in [:(4^n)] do
            let a : Raw := (2,2,2,t,[row1,row2],word n k)
            for d in [:5] do
              let ref := (Size.Enum.rows (alphabet 2) d).find? fun v => decide (Good a v)
              unless enumerate a d == ref do throw (IO.userError s!"search mismatch {a} {d}")
              batch := batch + 1
  IO.println s!"{batch} guided searches passed against exhaustive enumeration"

#eval tests
end LiftOracle
