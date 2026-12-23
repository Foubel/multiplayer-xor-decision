import MagRShift

/-!
Les translations à gauche passent au quotient et y forment une
représentation du groupe libre. La conjugaison par le décalage y
réalise le changement de lettres p ↦ (p+1) p.
-/
namespace XG.MW.Reflection
noncomputable section
open XG.Aug

variable {X : Type} (w : X → ℕ) (N : ℕ)

def mulQ (g : FreeGroup X) : Module.End ℤ (Q w N) :=
  (part w N).mapQ (part w N) (LinearMap.mulLeft ℤ (atom g))
    (fun _ hz => left _ hz)

theorem mulQ_tr (g : FreeGroup X) (x : ZR (FreeGroup X)) :
    mulQ w N g (tr w N x) = tr w N (atom g*x) := rfl

theorem mulQ_one (z : Q w N) : mulQ w N 1 z = z := by
  obtain ⟨x, rfl⟩ := tr_surj w N z
  rw [mulQ_tr, atom_one, one_mul]

theorem mulQ_mul (g h : FreeGroup X) (z : Q w N) :
    mulQ w N (g*h) z = mulQ w N g (mulQ w N h z) := by
  obtain ⟨x, rfl⟩ := tr_surj w N z
  rw [mulQ_tr, mulQ_tr, mulQ_tr, atom_mul, mul_assoc]

def regular : FreeGroup X →* (Q w N ≃ₗ[ℤ] Q w N) where
  toFun g := {
    toLinearMap := mulQ w N g
    invFun := mulQ w N g⁻¹
    left_inv := fun z => by
      change mulQ w N g⁻¹ (mulQ w N g z) = z
      rw [← mulQ_mul, inv_mul_cancel, mulQ_one]
    right_inv := fun z => by
      change mulQ w N g (mulQ w N g⁻¹ z) = z
      rw [← mulQ_mul, mul_inv_cancel, mulQ_one] }
  map_one' := LinearEquiv.ext (mulQ_one w N)
  map_mul' g h := LinearEquiv.ext (mulQ_mul w N g h)

theorem regular_tr (g : FreeGroup X) (x : ZR (FreeGroup X)) :
    regular w N g (tr w N x) = tr w N (atom g*x) := rfl

theorem regular_raises (x : X) :
    Raises (w x) (regular w N (FreeGroup.of x)).toLinearMap := by
  rintro i _ ⟨z, hz, rfl⟩
  change regular w N (FreeGroup.of x) (tr w N z) - tr w N z ∈ _
  rw [regular_tr, ← map_sub]
  exact ⟨_, W.mul (W.letter x) hz,
    by rw [Aug.diff_eq, sub_mul, one_mul]⟩

theorem regular_detect {g : FreeGroup X}
    (h : regular w N g (tr w N 1) = tr w N 1) : W w N (diff g) := by
  rw [regular_tr, mul_one] at h
  rw [← tr_zero, Aug.diff_eq, map_sub, h, sub_self]

theorem shift_conj (a : X) (ha : 0 < w a) (g : FreeGroup (Y a)) :
    shiftAuto w a N ha * regular (next w a) N g * (shiftAuto w a N ha)⁻¹ =
      regular (next w a) N (shift a g) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply LinearEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := tr_surj (next w a) N z
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, regular_tr, shiftAuto_tr, shiftAuto_tr,
    regular_tr, map_mul, rmap_atom]

end
end XG.MW.Reflection
