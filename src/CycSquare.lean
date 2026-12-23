import CycDilationDef
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-! Functional calculus is needed only for a square root that commutes
with every operator commuting with the original effect. -/
namespace XG.Cyclic
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem root_effect (A : V →L[ℂ] V) (ha : Sym A) (hp : Good A) :
    ∃ B : V →L[ℂ] V, Sym B ∧ B * B = A ∧ ∀ T, Commute A T → Commute B T := by
  have hn : 0 ≤ A := by
    refine ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨ha,fun x => ?_⟩
    change 0 ≤ (inner ℂ (A x) x).re
    rw [ha x x]
    exact hp x
  have hs := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)
  refine ⟨CFC.sqrt A, hs.inner_left_eq_inner_right, CFC.sqrt_mul_sqrt_self A hn, ?_⟩
  intro T h
  exact h.cfcₙ_nnreal NNReal.sqrt

theorem root_family {r : ℕ} [NeZero r] (P : ZMod r → V →L[ℂ] V)
    (ha : ∀ a, Sym (P a)) (hp : ∀ a, Good (P a)) (ht : ∑ a, P a = 1) :
    ∃ S : ZMod r → V →L[ℂ] V, (∀ a, Sym (S a)) ∧ ∑ a, S a * S a = 1 ∧
      (∀ a, S a * S a = P a) ∧ ∀ T, (∀ a, Commute (P a) T) → ∀ a, Commute (S a) T := by
  choose S hs he hc using fun a => root_effect _ (ha a) (hp a)
  exact ⟨S,hs,by simp only [he,ht],he,fun T h a => hc a T (h a)⟩

#print axioms root_family
end
end XG.Cyclic
