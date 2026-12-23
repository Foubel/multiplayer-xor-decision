import CostFit
import CostBounds
import CostKernel
import XorMain

/-! A single modular kernel test is sufficient. The matrix need never
mention unused labels, high-dimensional tensor products or strategies. -/
namespace XG.RatPoly
variable {k m n s : ℕ}

theorem correct_at (q : Table k m n) (t : Targets m) (h : LiftAt q (s+1) 2) :
    (Valid q t ↔ Test q t s) :=
  ⟨fun a => test_of_truncated q t ((h.valid q t).mp a),valid_of_test q t⟩

def degree (k : ℕ) := Grid.bound k 2 - 1

theorem degree_eq (k : ℕ) : degree k + 1 = Grid.bound k 2 := by
  have := lifting.1 k 2 le_rfl
  unfold degree
  omega

theorem valid_test (q : Table k m n) (t : Targets m) :
    Valid q t ↔ Test q t (degree k) := by
  apply correct_at
  rw [degree_eq]
  exact lifting.2 q 2 le_rfl

theorem valid_mod (q : Table k m n) (t : Targets m) :
    Valid q t ↔ ModTest q t (degree k) :=
  (valid_test q t).trans (mod_test _ _ _)

def decideAt (s : ℕ) (q : Table k m n) (t : Targets m) : Bool :=
  Bits.Kernel.run (budget k m s) (fun j i => (gram q s j i).natAbs)
    (labels k s t)

theorem decideAt_spec (s : ℕ) (q : Table k m n) (t : Targets m) :
    decideAt s q t = true ↔ ModTest q t s := by
  rw [decideAt, Bits.Kernel.run_spec (budget_pos k m s)]
  simp only [ModTest, gram, Int.natAbs_natCast, Int.cast_natCast]

def decision : Algorithm := fun {k _ _} q t => decideAt (degree k) q t

theorem decision_spec (q : Table k m n) (t : Targets m) :
    decision q t = true ↔ Valid q t :=
  (decideAt_spec _ _ _).trans (valid_mod _ _).symm

theorem decision_lattice (q : Table k m n) (t : Targets m) :
    decision q t = true ↔ LatticeTest q t (Grid.bound k 2) :=
  (decision_spec q t).trans ((LiftAt.valid q t (lifting.2 q 2 le_rfl)).trans
    (truncated_iff_lattice q t _))

#print axioms valid_test
#print axioms decision
#print axioms decision_lattice
end XG.RatPoly
