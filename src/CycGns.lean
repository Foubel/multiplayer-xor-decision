import CycGnsStrategy
import CycMain
import CycTwo

/-! States on abstract unital C*-algebras give exactly the same
conditional probabilities as vector-state commuting measurements. -/
namespace XG.Cyclic.Algebraic
noncomputable section
open scoped ComplexOrder
universe u v
variable {k m n r : ℕ} [NeZero r]

theorem tables (D : (Fin k → Fin n) → (Fin k → ZMod r) → ℝ) :
    (∃ (A : Type u) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
      (M : Model k n r A), M.probability = D) ↔
    (∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (_ : CompleteSpace V) (M : POVM k n r V), M.probability = D) := by
  constructor
  · rintro ⟨_,_,_,_,M,rfl⟩
    exact ⟨M.φ.GNS,inferInstance,inferInstance,inferInstance,M.toPOVM,M.toPOVM_probability⟩
  · rintro ⟨_,_,_,_,M,rfl⟩
    exact ⟨_,_,_,_,ofPOVM M,ofPOVM_probability M⟩

variable (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

def score (D : (Fin k → Fin n) → (Fin k → ZMod r) → ℝ) :=
  ∑ e, p e * ∑ a : Fin k → ZMod r,
    if ∑ i, a i = t e then D (fun i => q i e) a else 0

def outcomes : Set ℝ :=
  {z | ∃ (A : Type u) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
    (M : Model k n r A), score q t p M.probability = z}

def value : ℝ := sSup (outcomes.{u} q t p)

theorem outcomes_eq : outcomes.{u} q t p = POVM.outcomes.{v} q t p := by
  suffices h : outcomes.{u} q t p = POVM.outcomes.{u} q t p by
    exact h.trans ((POVM.outcomes_eq.{u} q t p).trans ((Cyclic.outcomes_eq.{u,v} q t p).trans
      (POVM.outcomes_eq.{v} q t p).symm))
  ext x
  constructor
  · rintro ⟨_,_,_,_,M,rfl⟩
    exact ⟨M.φ.GNS,inferInstance,inferInstance,inferInstance,M.toPOVM,congrArg (score q t p) M.toPOVM_probability⟩
  · rintro ⟨_,_,_,_,M,rfl⟩
    exact ⟨_,_,_,_,ofPOVM M,rfl⟩

theorem value_eq : value.{u} q t p = POVM.commutingValue.{v} q t p :=
  congrArg sSup (outcomes_eq q t p)

theorem criterion (hr : 2 ≤ r) (hp : Law p) :
    (value.{u} q t p = 1 ↔ Factor.Perfect q t) ∧
    (Code.decideCode (Code.encodeGame q t) = true ↔ value.{u} q t p = 1) ∧
    (value.{u} q t p = 1 ↔ 1 ∈ outcomes.{u} q t p) := by
  obtain ⟨_,_,_,_,_,_,hs⟩ := Cyclic.main.{u}
  obtain ⟨_,a,b,_⟩ := hs hr q t p hp
  rw [value_eq.{u,u},outcomes_eq.{u,u}]
  refine ⟨b,a,?_⟩
  rw [POVM.outcomes_eq,POVM.value_eq.{u,u}]
  exact (projective q t p hp).1

theorem sigma (t' : XG.Targets m) (hp : Law p) :
    value.{u} q t' p = 1 ↔ BWH.sigma k n ∉ BWH.H q t' := by
  rw [value_eq.{u,u},Two.positive_value.{u,u}]
  exact (BWH.criterion.{u} q t' p hp).2.1.symm

#print axioms tables
#print axioms criterion
#print axioms sigma
end
end XG.Cyclic.Algebraic
