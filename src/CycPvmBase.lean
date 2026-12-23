import CycPlay

/-! Projective measurements for a cyclic answer set. The Hilbert space can
be in any universe. Distinct players commute on all pairs of questions. -/
namespace XG.Cyclic
noncomputable section

variable {r : ℕ} [NeZero r]

theorem root_add (x y : ZMod r) : root (x + y) = root x * root y :=
  AddChar.map_add_eq_mul _ _ _

@[simp] theorem root_zero : root (0 : ZMod r) = 1 := AddChar.map_zero_eq_one _

@[simp] theorem norm_root (x : ZMod r) : ‖root x‖ = 1 := Circle.norm_coe _

theorem root_injective : Function.Injective (root (r := r)) := ZMod.injective_stdAddChar

theorem root_eq_one {x : ZMod r} : root x = 1 ↔ x = 0 := by
  rw [← root_zero (r := r), root_injective.eq_iff]

theorem root_nsmul (i : ℕ) (x : ZMod r) : root (i • x) = root x ^ i :=
  AddChar.map_nsmul_eq_pow _ _ _

theorem root_power (x : ZMod r) : root x ^ r = 1 := by
  rw [← root_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,root_zero]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A finite family of self-adjoint, mutually orthogonal projections
whose sum is the identity. -/
structure Projections {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → V →L[ℂ] V) : Prop where
  adj : ∀ i x y, inner ℂ (P i x) y = inner ℂ x (P i y)
  pair : ∀ i j, P i * P j = if i = j then P i else 0
  unit : ∑ i, P i = 1

@[ext] structure PVM (k n r : ℕ) [NeZero r] (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  ξ : V
  unit : ‖ξ‖ = 1
  P : Fin k → Fin n → ZMod r → V →L[ℂ] V
  pvm : ∀ i x, Projections (P i x)
  cross : ∀ i j, i ≠ j → ∀ x y a b, Commute (P i x a) (P j y b)

/-- Forget the inverse of an isometry, retaining its underlying operator. -/
def asOp : (V ≃ₗᵢ[ℂ] V) →* (V →L[ℂ] V) where
  toFun U := U.toContinuousLinearEquiv.toContinuousLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem asOp_apply (U : V ≃ₗᵢ[ℂ] V) (x : V) : asOp U x = U x := rfl

theorem asOp_injective : Function.Injective (asOp (V := V)) := by
  intro U W h
  exact LinearIsometryEquiv.ext (fun v => DFunLike.congr_fun h v)

end
end XG.Cyclic
