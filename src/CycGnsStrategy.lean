import CycGnsVector
import CycEffect

/-! States on unital C*-algebras, with positive effects summing to
one at every local measurement. Different players' effects commute.
There is no assumption of a vector realization. -/
namespace XG.Cyclic.Algebraic
noncomputable section
open scoped ComplexOrder InnerProductSpace
universe u

structure Model (k n r : ℕ) [NeZero r] (A : Type u)
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] where
  φ : A →ₚ[ℂ] ℂ
  unit : φ 1 = 1
  P : Fin k → Fin n → ZMod r → A
  nonneg : ∀ i x a, 0 ≤ P i x a
  total : ∀ i x, ∑ a, P i x a = 1
  cross : ∀ i j, i ≠ j → ∀ x y a b, Commute (P i x a) (P j y b)

variable {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {k n r : ℕ} [NeZero r]

namespace Model
variable (M : Model k n r A)

def probability (x : Fin k → Fin n) (a : Fin k → ZMod r) :=
  (M.φ ((List.finRange k).map fun i => M.P i (x i) (a i)).prod).re

def toPOVM : POVM k n r M.φ.GNS where
  ξ := vector M.φ
  unit := vector_unit _ M.unit
  P i x a := M.φ.gnsStarAlgHom (M.P i x a)
  total i x := by rw [← map_sum,M.total,map_one]
  adj i x a := (vector_pos M.φ (M.nonneg i x a)).inner_left_eq_inner_right
  pos i x a v := ((vector_pos M.φ (M.nonneg i x a)).inner_nonneg_right v).1
  cross i j h x y a b := (M.cross i j h x y a b).map M.φ.gnsStarAlgHom

theorem toPOVM_probability : M.toPOVM.probability = M.probability := by
  funext x a
  unfold probability
  rw [← state]
  simp only [map_list_prod,List.map_map,Function.comp_def]
  rfl
end Model

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def evaluate (v : V) : (V →L[ℂ] V) →ₗ[ℂ] ℂ where
  toFun T := inner ℂ v (T v)
  map_add' T S := by simp [inner_add_right]
  map_smul' c T := by simp [inner_smul_right]

def expectation (v : V) : (V →L[ℂ] V) →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (evaluate v) (fun _ h =>
    (ContinuousLinearMap.nonneg_iff_isPositive.mp h).inner_nonneg_right v)

def ofPOVM (M : POVM k n r V) : Model k n r (V →L[ℂ] V) where
  φ := expectation M.ξ
  unit := by
    change inner ℂ M.ξ M.ξ = 1
    simp [inner_self_eq_norm_sq_to_K,M.unit]
  P := M.P
  total := M.total
  nonneg i x a := by
    refine ContinuousLinearMap.nonneg_iff_isPositive.mpr ⟨M.adj i x a,fun v => ?_⟩
    change 0 ≤ (inner ℂ (M.P i x a v) v).re
    rw [M.adj i x a v v]
    exact M.pos i x a v
  cross := M.cross

theorem ofPOVM_probability (M : POVM k n r V) :
    (ofPOVM M).probability = M.probability := rfl

#print axioms Model.toPOVM_probability
#print axioms ofPOVM_probability
end
end XG.Cyclic.Algebraic
