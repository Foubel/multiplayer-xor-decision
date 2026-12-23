import CycMod
import CycKernel
import CycVector

/-! The decision predicate is computed by one modular elimination
over the cyclic ring with modulus r^b. All vectors are homogeneous. -/
namespace XG.Cyclic
open RatPoly
variable {k m n r : ℕ} [NeZero r]

def decideAt (s : ℕ) (q : Table k m n) (t : Targets m r) : Bool :=
  Bits.CycKernel.run r (budget k m s) (fun j i => (gram q s j i).natAbs)
    (labels k s t)

theorem decideAt_spec (s : ℕ) (q : Table k m n) (t : Targets m r) :
    decideAt s q t = true ↔ ModTest q t s := by
  rw [decideAt,Bits.CycKernel.run_spec (budget_pos k m s)]
  simp only [ModTest,gram,Int.natAbs_natCast,Int.cast_natCast]

def decision (q : Table k m n) (t : Targets m r) := decideAt (degree k) q t

theorem decision_spec (q : Table k m n) (t : Targets m r) :
    decision q t = true ↔ Valid q t :=
  (decideAt_spec _ _ _).trans (valid_mod _ _).symm

theorem decision_lattice (q : Table k m n) (t : Targets m r) :
    decision q t = true ↔ LatticeTest q t (Grid.bound k 2) :=
  (decision_spec q t).trans (valid_lattice q t)

theorem specializes (q : Table k m n) (t : Targets m 2) :
    decision q t = RatPoly.decision q t := by
  apply Bool.eq_iff_iff.mpr
  rw [decision_spec, RatPoly.decision_spec]
  rfl

#print axioms decision_spec
#print axioms specializes
end XG.Cyclic
