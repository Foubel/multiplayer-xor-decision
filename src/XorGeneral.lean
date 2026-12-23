import WireMain
import Bound

/-!
The primary specification. Each property is proved for arbitrary finite k
and the depth function has no game-dependent parameter. The use of
projectors and Born probabilities is explicit in the last conjunct.
-/
namespace XG

theorem general :
    Primrec₂ Grid.bound ∧
    Lifts Grid.bound ∧ LatticeEquality Grid.bound ∧
    FiniteRealization ∧ Decides decideXor ∧
    Computable Wire.decideCode ∧
    ∀ {k m n} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ), Law p →
      (Wire.decideCode (Wire.encodeGame q t) = true ↔ Binary.commutingValue q t p = 1) ∧
      (Binary.commutingValue q t p = 1 ↔ Binary.TensorPerfect q t) := by
  refine ⟨Grid.primrec_bound, lifting, certificate.1, certificate.2.1, certificate.2.2,
    Wire.computable_code, ?_⟩
  intro k m n q t p hp
  exact ⟨(Wire.uniform_decision.2 q t p hp).1, Binary.threshold q t p hp⟩

#print axioms general
end XG
