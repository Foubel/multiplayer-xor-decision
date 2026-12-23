import MagRQuotient

/-!
Test d'une filtration pondérée par une représentation. Si chaque lettre
agit par un automorphisme dont la différence à l'identité augmente le
degré du poids requis, les éléments d'ordre N agissent par zéro sur le
quotient. La filtration du quotient peut utiliser un autre alphabet.
-/
namespace XG.MW.Reflection
noncomputable section
open XG.Aug

variable {X Z : Type} {w : X → ℕ} {u : Z → ℕ} {N : ℕ}

def toEnd (M : Type) [AddCommGroup M] [Module ℤ M] :
    (M ≃ₗ[ℤ] M) →* Module.End ℤ M where
  toFun e := e.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

variable (ρ : FreeGroup X →* (Q u N ≃ₗ[ℤ] Q u N))

def act : ZR (FreeGroup X) →ₐ[ℤ] Module.End ℤ (Q u N) :=
  MonoidAlgebra.lift ℤ _ _ ((toEnd _).comp ρ)

theorem act_atom (g : FreeGroup X) (v : Q u N) : act ρ (atom g) v = ρ g v := by
  change act ρ (MonoidAlgebra.of ℤ _ g) v = _
  rw [act, MonoidAlgebra.lift_of]
  rfl

theorem act_diff (g : FreeGroup X) (v : Q u N) :
    act ρ (diff g) v = ρ g v - v := by
  rw [Aug.diff_eq, map_sub, map_one, LinearMap.sub_apply, act_atom]
  rfl

variable (hw : ∀ x, 0 < w x)
  (hρ : ∀ x, Raises (w x) (ρ (FreeGroup.of x)).toLinearMap)

include hw hρ

theorem word_preserves (g : FreeGroup X) {i : ℕ} {v : Q u N} (hv : v ∈ piece u N i) :
    ρ g v ∈ piece u N i := by
  induction g using FreeGroup.induction_on generalizing v with
  | one => rw [map_one]; exact hv
  | of x => exact (hρ x).stable hv
  | inv_of x _ =>
    apply (hρ x).reflect (hw x)
    change ρ (FreeGroup.of x) (ρ (FreeGroup.of x)⁻¹ v) ∈ _
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    exact hv
  | mul x y hx hy =>
    rw [map_mul, LinearEquiv.mul_apply]
    exact hx (hy hv)

theorem act_preserves (z : ZR (FreeGroup X)) {i : ℕ} {v : Q u N} (hv : v ∈ piece u N i) :
    act ρ z v ∈ piece u N i := by
  induction z using atom_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  | smul c x hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ _ hx
  | basis g => rw [act_atom]; exact word_preserves ρ hw hρ g hv

theorem act_piece {j : ℕ} {z : ZR (FreeGroup X)} (hz : W w j z)
    {i : ℕ} {v : Q u N} (hv : v ∈ piece u N i) :
    act ρ z v ∈ piece u N (j+i) := by
  induction hz generalizing i v with
  | base z => rw [Nat.zero_add]; exact act_preserves ρ hw hρ z hv
  | letter x => rw [act_diff]; exact hρ x i v hv
  | zero j => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add _ _ hx hy =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ (hx hv) (hy hv)
  | smul c _ hx =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hx hv)
  | mul _ _ hx hy =>
    rw [map_mul, Module.End.mul_apply, Nat.add_assoc]
    exact hx (hy hv)
  | lower h _ hx => exact piece_anti u N (Nat.add_le_add_right h _) (hx hv)

theorem act_trivial {g : FreeGroup X} (hg : W w N (diff g)) (v : Q u N) : ρ g v = v := by
  have h := eq_zero u N (Nat.le_refl N) (act_piece ρ hw hρ hg (piece_zero u N v))
  rwa [act_diff, sub_eq_zero] at h

end
end XG.MW.Reflection
