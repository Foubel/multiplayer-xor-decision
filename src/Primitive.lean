import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Group.TypeTags.Basic

/-! Discrete antidifferentiation on a free group with values in an
arbitrary additive group. The simultaneous identities hold at every
vertex. No finiteness of the alphabet is required. -/
namespace XG.Prim
noncomputable section
open SemidirectProduct
variable {Y W M : Type} [Group W] [AddCommGroup M]

def trans (W M : Type) [Group W] [AddCommGroup M] :
    W →* MulAut (Multiplicative (W → M)) where
  toFun g :=
    { toFun := fun u => Multiplicative.ofAdd (fun x => u.toAdd (x*g))
      invFun := fun u => Multiplicative.ofAdd (fun x => u.toAdd (x*g⁻¹))
      left_inv := by intro u; simp
      right_inv := by intro u; simp
      map_mul' := by intro u v; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd (fun a => x.toAdd (a*1)) = x
    simp
  map_mul' g h := by
    apply MulEquiv.ext
    intro x
    change Multiplicative.ofAdd (fun a => x.toAdd (a*(g*h))) =
      Multiplicative.ofAdd (fun a => x.toAdd (a*g*h))
    simp [mul_assoc]

abbrev Walk (Y M : Type) [AddCommGroup M] :=
  Multiplicative (FreeGroup Y → M) ⋊[trans (FreeGroup Y) M] FreeGroup Y

variable (f : Y → FreeGroup Y → M)

def walk : FreeGroup Y →* Walk Y M :=
  FreeGroup.lift fun y => ⟨Multiplicative.ofAdd (f y),FreeGroup.of y⟩

theorem walk_right (x : FreeGroup Y) : (walk f x).right = x := by
  have e : rightHom.comp (walk f) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro y
    rw [MonoidHom.comp_apply, walk, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun e x

def integrate (x : FreeGroup Y) : M := (walk f x).left.toAdd 1

@[simp] theorem integrate_one : integrate f 1 = 0 := by
  rw [integrate,map_one]
  rfl

theorem integrate_letter (x : FreeGroup Y) (y : Y) :
    integrate f (x * FreeGroup.of y) = integrate f x + f y x := by
  rw [integrate, map_mul, mul_left, walk_right, toAdd_mul, Pi.add_apply]
  have h : walk f (FreeGroup.of y) =
      (⟨Multiplicative.ofAdd (f y),FreeGroup.of y⟩ : Walk Y M) := FreeGroup.lift_apply_of
  rw [h]
  change integrate f x + f y (1 * x) = _
  rw [one_mul]

end
end XG.Prim
