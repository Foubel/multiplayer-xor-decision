import Complete
import BWHDecision
import Support

/-! The three formulations, side by side. The group problem only asks
about the distinguished central sign in the actual clause subgroup. -/
namespace XG

universe u

theorem binary_results :
    Primrec₂ Grid.bound ∧ Pointed.LatticeEquality Grid.bound ∧
    Primrec Wire.decideCode ∧ Primrec BWH.memberCode ∧ Primrec Support.decideCode ∧
    (∀ {k m n} (q : Table k m n) (t : Targets m),
      (BWH.memberCode (Wire.encodeGame q t) = true ↔ BWH.sigma k n ∈ BWH.H q t) ∧
      (Wire.decideCode (Wire.encodeGame q t) = true ↔ BWH.sigma k n ∉ BWH.H q t) ∧
      ∀ p : Fin m → ℝ, Law p →
        (BWH.sigma k n ∉ BWH.H q t ↔ Binary.Large.Effect.commutingValue.{u} q t p = 1) ∧
        (BWH.sigma k n ∉ BWH.H q t ↔ Binary.Factor.Perfect q t) ∧
        (BWH.sigma k n ∉ BWH.H q t ↔ Size.Bounded q t)) := by
  refine ⟨Grid.primrec_bound,Pointed.latticeEquality,Size.code_primrec,
    BWH.member_primrec,Support.code_primrec,?_⟩
  intro k m n q t
  refine ⟨BWH.member_spec q t,BWH.decision q t,?_⟩
  intro p hp
  obtain ⟨_,a,_,b,c,_⟩ := BWH.criterion.{u} q t p hp
  exact ⟨a,b,c⟩

#print axioms binary_results
end XG
