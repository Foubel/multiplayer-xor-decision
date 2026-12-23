import CycKernelTest
import CostFast

/-!
For direct evaluation, materialize intermediate row vectors and stop
each Euclidean loop at the first zero remainder. The result agrees with
both the cyclic test and, at modulus two, the original binary test.
-/

namespace Bits.CycKernel
open Reduction XG.RatPoly.Fast

variable {N r b : ℕ}

def fast (r b : ℕ) [NeZero r] (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r) : Bool :=
  let B := r.size*b+1
  let L := (eager (equations r b a)).foldl (fun l v => eager (stepRows B l v)) (units (r^b) N)
  let f := row (liftLabels b u)
  L.all fun x => decide ((f x).val % r = 0)

theorem fast_eq (r b : ℕ) [NeZero r] (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r) :
    fast r b a u = run r b a u := by
  simp only [fast,eager_eq,stepRows_eq,run,runAt,generators,Kernel.rows,List.foldl_map]

theorem fast_spec [NeZero r] (hb : 1 ≤ b) (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r) :
    fast r b a u = true ↔
      ∀ x : Fin N → ZMod (r^b), (∀ i, ∑ j, x j * (a j i : ZMod (r^b)) = 0) →
        (∑ j, ((x j).val : ZMod r) * u j) = 0 := by
  rw [fast_eq,run_spec hb]

theorem run_two (hb : 1 ≤ b) (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod 2) :
    run 2 b a u = Kernel.run b a u :=
  Bool.eq_iff_iff.mpr ((run_spec hb a u).trans (Kernel.run_spec hb a u).symm)

theorem fast_two (hb : 1 ≤ b) (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod 2) :
    fast 2 b a u = XG.RatPoly.Fast.kernel b a u := by
  rw [fast_eq,run_two hb,kernel_eq]

#print axioms fast_spec
#print axioms fast_two
end Bits.CycKernel

