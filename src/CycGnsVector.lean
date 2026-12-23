import CycSquare
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-! The distinguished vector of a normalized positive functional.
This also covers nonfaithful states, via the completion of a seminorm. -/
namespace XG.Cyclic.Algebraic
noncomputable section
open scoped ComplexOrder InnerProductSpace
open PositiveLinearMap
universe u

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (φ : A →ₚ[ℂ] ℂ)

def vector : φ.GNS := (φ.toPreGNS (1 : A) : φ.GNS)

theorem vector_apply (a : A) :
    φ.gnsStarAlgHom a (vector φ) = (φ.toPreGNS a : φ.GNS) := by
  change (φ.leftMulMapPreGNS a).completion _ = _
  simp [vector]

theorem state (a : A) :
    inner ℂ (vector φ) (φ.gnsStarAlgHom a (vector φ)) = φ a := by
  rw [vector_apply]
  simp [vector,UniformSpace.Completion.inner_coe,preGNS_inner_def]

theorem vector_unit (h : φ 1 = 1) : ‖vector φ‖ = 1 := by
  have he := state φ 1
  rw [map_one,one_apply_eq_self,h] at he
  have e := congrArg Complex.re he
  change (inner ℂ (vector φ) (vector φ)).re = 1 at e
  have hsq : ‖vector φ‖^2 = (1 : ℝ) :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (vector φ)).symm.trans e
  nlinarith only [hsq,norm_nonneg (vector φ)]

theorem vector_pos {a : A} (h : 0 ≤ a) : (φ.gnsStarAlgHom a).IsPositive := by
  apply ContinuousLinearMap.nonneg_iff_isPositive.mp
  obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  rw [map_mul,map_star]
  exact star_mul_self_nonneg _

end
end XG.Cyclic.Algebraic
