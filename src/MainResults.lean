import XorGeneral
import Pointed
import PvmLargeWire
import EffectMain
import AugAbelian
import AugKCenter
import ChainC2
import ChainJets
import ChainReview

/-! Final specification for the three primary objectives, including the
pointed formulation, arbitrary universes of Hilbert spaces, and arbitrary
binary effects. Each of the imported intermediate results can be checked
separately. The computations use no oracle for real weights. -/

namespace XG
universe u

theorem main_results :
    Primrec₂ Grid.bound ∧
    Lifts Grid.bound ∧ LatticeEquality Grid.bound ∧
    Pointed.Lifts Grid.bound ∧ Pointed.LatticeEquality Grid.bound ∧
    Computable Wire.decideCode ∧
    ∀ {k m n} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ), Law p →
      (Wire.decideCode (Wire.encodeGame q t) = true ↔
        Binary.Large.Effect.commutingValue.{u} q t p = 1) ∧
      (Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
        Binary.Large.commutingValue.{u} q t p = 1) ∧
      (Binary.Large.commutingValue.{u} q t p = 1 ↔
        Binary.Factor.Perfect q t) ∧
      (Binary.Factor.Perfect q t ↔ LatticeTest q t (Grid.bound k 2)) := by
  refine ⟨Grid.primrec_bound, lifting, certificate.1, Pointed.lifting,
          Pointed.latticeEquality, Wire.computable_code, ?_⟩
  intro k m n q t p hp
  obtain ⟨a,_,b,c⟩ := Effect.certificate.{u} q t p hp
  have he := (four_way q t p hp).2.2
  exact ⟨a,b,c, ((Binary.Factor.perfect_eq q t p hp).trans
    (Binary.tensor_iff q t)).trans he.symm⟩

#print axioms main_results
end XG
