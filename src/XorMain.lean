import MainBridge
import GridCorrection
import ConeComplete

/-! Unconditional lifting, finite realization and uniform decision for every
finite number of players. No game-specific auxiliary datum enters the program. -/
namespace XG

theorem lifting : Lifts Grid.bound :=
  Grid.lifts_of_corrections Grid.corrections

def decideXor : Algorithm := decisionFrom lifting

theorem certificate :
    LatticeEquality Grid.bound ∧ FiniteRealization ∧ Decides decideXor :=
  bridge lifting

theorem four_way {k m n : ℕ} (q : Table k m n) (t : Targets m)
    (p : Fin m → ℝ) (hp : Law p) :
    (decideXor q t = true ↔ commutingValue q t p = 1) ∧
    (commutingValue q t p = 1 ↔ LatticeTest q t (Grid.bound k 2)) ∧
    (LatticeTest q t (Grid.bound k 2) ↔ TensorPerfect q t) :=
  test_threshold q t p hp lifting

#print axioms lifting
#print axioms decideXor
#print axioms certificate
#print axioms four_way

end XG
