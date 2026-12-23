import AugPair
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Basis.Prod

/-! Trois conséquences du scindage local sur les entiers. -/

namespace XG.Aug
noncomputable section
open scoped TensorProduct

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

theorem free_submodule [Module.Free ℤ X] (S : Submodule ℤ X) :
    Module.Free ℤ S :=
  XG.free_of_injective S.subtype S.injective_subtype

theorem free_extension [Module.Free ℤ X] [Module.Free ℤ Z]
    (i : X →ₗ[ℤ] Y) (p : Y →ₗ[ℤ] Z) (hi : Function.Injective i)
    (hp : Function.Surjective p) (h : ∀ y, p y = 0 ↔ ∃ x, i x = y) :
    Module.Free ℤ Y := by
  let f := i.coprod (sec p hp)
  have he (x : X) (z : Z) : p (f (x, z)) = z := by
    change p (i x + sec p hp z) = z
    rw [map_add, sec_spec, (h _).mpr ⟨x, rfl⟩, zero_add]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, z⟩ ⟨w, t⟩ ee
      have ez : z = t := (he x z).symm.trans ((congrArg p ee).trans (he w t))
      subst t
      have ex : x = w := hi (add_right_cancel
        (show i x + sec p hp z = i w + sec p hp z from ee))
      rw [ex]
    · intro y
      obtain ⟨x, hx⟩ := (h (y - sec p hp (p y))).mp (by rw [map_sub, sec_spec, sub_self])
      exact ⟨(x, p y), by change i x + sec p hp (p y) = y; rw [hx, sub_add_cancel]⟩
  exact Module.Free.of_equiv (LinearEquiv.ofBijective f hf)

def retreat (S : Submodule ℤ Y) [Module.Free ℤ (Y ⧸ S)] : Y →ₗ[ℤ] S :=
  (LinearMap.id - (sec S.mkQ S.mkQ_surjective).comp S.mkQ).codRestrict S (by
    intro x
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (x - sec S.mkQ S.mkQ_surjective (S.mkQ x)) = 0
    rw [map_sub, sec_spec, sub_self])

theorem retreat_sub (S : Submodule ℤ Y) [Module.Free ℤ (Y ⧸ S)] (y : S) :
    retreat S (S.subtype y) = y := by
  apply Subtype.ext
  change (y : Y) - sec S.mkQ S.mkQ_surjective (S.mkQ y) = y
  have he : S.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero S).mpr y.property
  rw [he, map_zero, sub_zero]

theorem tensor_sub_injective (X : Type) [AddCommGroup X] (S : Submodule ℤ Y)
    [Module.Free ℤ (Y ⧸ S)] : Function.Injective (S.subtype.lTensor X) := by
  apply Function.LeftInverse.injective (g := (retreat S).lTensor X)
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul x y => rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, retreat_sub]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

theorem tensor_sub_exact (X : Type) [AddCommGroup X] (S : Submodule ℤ Y)
    {w : X ⊗[ℤ] Y} (hw : S.mkQ.lTensor X w = 0) :
    ∃ z, S.subtype.lTensor X z = w := by
  apply LinearMap.mem_range.mp
  rw [← lTensor_mkQ]
  exact hw

end
end XG.Aug
