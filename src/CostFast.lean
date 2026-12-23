import CostTest

/-! Eager evaluator of the modular kernel test. This is a separate
implementation of the uniform criterion, designed for small examples
in Lean. It does not interpret the bit-cost machine's traces. -/
namespace XG.RatPoly.Fast
open Bits Bits.Reduction Bits.Kernel

variable {m n : ℕ}

def scale (a : ℕ) (x : Vec m n) : Vec m n :=
  fun i => (a : ZMod m) * x i

theorem scale_eq (a : ℕ) (x : Vec m n) : scale a x = a • x := by
  funext i
  simp [scale, nsmul_eq_mul]

def stepE (s : State (Vec m n)) : State (Vec m n) :=
  let (d,a,y,x) := s
  if a = 0 then s else (a,d % a,x,y - scale (d / a) x)

theorem stepE_eq : @stepE m n = tick := by
  funext s
  simp only [stepE,tick,scale_eq]

/-- At a zero remainder the rest of the prescribed ticks are identities. -/
def gcdE : ℕ → State (Vec m n) → State (Vec m n)
  | 0, s => s
  | i+1, s => if s.2.1 = 0 then s else gcdE i (stepE s)

theorem gcdE_eq (i : ℕ) (s : State (Vec m n)) : gcdE i s = tick^[i] s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [gcdE,stepE_eq]
    split
    · rename_i h
      exact (Function.iterate_fixed (tick_fixed s h) (i+1)).symm
    · rw [ih,Function.iterate_succ_apply]

def updateE (b : ℕ) (f : Vec m n →+ ZMod m) (p : ℕ × Vec m n) (x : Vec m n) :=
  let s := gcdE (2*b+2) (p.1,(f x).val,p.2,x)
  (s.1,s.2.2.1)

theorem updateE_eq (b : ℕ) (f : Vec m n →+ ZMod m) : updateE b f = update b f := by
  funext p x
  simp only [updateE,update,gcdE_eq]

def stepRows (b : ℕ) (L : List (Vec m n)) (v : Vec m n) : List (Vec m n) :=
  let f := row v
  let p := L.foldl (updateE b f) (m,0)
  L.map (fun x => x - scale ((f x).val / p.1) p.2) ++
    [scale (m / p.1) p.2]

theorem stepRows_eq (b : ℕ) : @stepRows m n b = fun L v => step b (row v) L := by
  funext L v
  simp only [stepRows,updateE_eq,scale_eq,step,pivot]
  rfl

def eager (L : List (Vec m n)) : List (Vec m n) :=
  let chunks := L.map (fun x => Vector.ofFn x)
  chunks.map (fun q => fun i => q[i])

theorem eager_eq (L : List (Vec m n)) : eager L = L := by
  simp [eager, Function.comp_def]

def kernel (b : ℕ) (a : Fin n → Fin n → ℕ) (u : Fin n → ZMod 2) : Bool :=
  let l := (eager (equations b a)).foldl (fun l v => eager (stepRows (b+1) l v)) (units (2^b) n)
  let f := row (liftLabels b u)
  l.all fun x => decide ((f x).val % 2 = 0)

theorem kernel_eq (b : ℕ) (a : Fin n → Fin n → ℕ) (u : Fin n → ZMod 2) :
    kernel b a u = run b a u := by
  simp only [kernel,eager_eq,stepRows_eq,run,generators,rows,List.foldl_map]

variable {k : ℕ}

def evalAt (s : ℕ) (q : Table k m n) (t : Targets m) : Bool :=
  kernel (budget k m s) (fun j i => (gram q s j i).natAbs) (labels k s t)

theorem evalAt_eq (s : ℕ) (q : Table k m n) (t : Targets m) :
    evalAt s q t = decideAt s q t := kernel_eq _ _ _

def solve : Algorithm := fun {k _ _} q t => evalAt (degree k) q t

theorem solve_spec (q : Table k m n) (t : Targets m) :
    solve q t = true ↔ Valid q t := by
  change evalAt (degree k) q t = true ↔ _
  rw [evalAt_eq]
  exact decision_spec q t

#print axioms solve
#print axioms solve_spec
end XG.RatPoly.Fast
