import ColorFirst
import Mathlib.GroupTheory.Abelianization.Defs

/-!
Contrôle indépendant de (2') pour une action qui permute une base libre.
Le groupe d'arrivée peut être un autre libre. L'hypothèse se lit dans
son abélianisé. Aucune hypothèse de liberté de l'action n'intervient.
-/

namespace XG.Grid.Review
noncomputable section
open XG.Aug RightDiff SemidirectProduct

variable {V C Y Z : Type} [Group V] [Group Z]

/-- Représentant additif des différences au premier ordre. -/
def letters (Y : Type) : FreeGroup Y →* Multiplicative (ZR (FreeGroup Y)) :=
  FreeGroup.lift fun y => Multiplicative.ofAdd (diff (FreeGroup.of y))

theorem letters_error (x : FreeGroup Y) :
    diff x - (letters Y x).toAdd ∈ fil (FreeGroup Y) 2 := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of c =>
    rw [letters, FreeGroup.lift_apply_of]
    simp
  | inv_of c ih =>
    rw [map_inv, toAdd_inv]
    have h := Col.first_mul (FreeGroup.of c)⁻¹ (FreeGroup.of c)
    rw [inv_mul_cancel, diff_one] at h
    convert Submodule.add_mem _ (Submodule.neg_mem _ h) (Submodule.neg_mem _ ih) using 1
    abel
  | mul x y hx hy =>
    rw [map_mul, toAdd_mul]
    convert Submodule.add_mem _ (Col.first_mul x y) (Submodule.add_mem _ hx hy) using 1
    abel

def lettersAb (Y : Type) :
    Additive (Abelianization (FreeGroup Y)) →ₗ[ℤ] ZR (FreeGroup Y) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x => (Abelianization.lift (letters Y) x.toMul).toAdd
    map_zero' := by simp
    map_add' := by intros; simp }

theorem lettersAb_of (x : FreeGroup Y) :
    lettersAb Y (Additive.ofMul (Abelianization.of x)) = (letters Y x).toAdd := by
  change (Abelianization.lift (letters Y) (Abelianization.of x)).toAdd = _
  rw [Abelianization.lift_apply_of]

variable (ρ : V →* MulAut (FreeGroup C)) (σ : V → C → C)
  (perm : ∀ v c, ρ v (FreeGroup.of c) = FreeGroup.of (σ v c))

theorem semi_generated {P : Subgroup (FreeGroup C ⋊[ρ] V)}
    (hl : ∀ c, inl (FreeGroup.of c) ∈ P) (hr : ∀ u, inr u ∈ P)
    (x : FreeGroup C ⋊[ρ] V) : x ∈ P := by
  have hx : inl x.left ∈ P := Jet.on_free (P.comap inl) hl _
  simpa only [inl_left_mul_inr_right] using P.mul_mem hx (hr x.right)

include perm in
theorem series_van (L : C → ZR Z) {H : ℕ}
    (h : ∀ c, Van (H+1) (fun u : V => L (σ u c))) (j : ℕ) :
    Van (j*(H+1)+1) (fun x : FreeGroup C ⋊[ρ] V => Jet.series L j x.left) := by
  induction j with
  | zero =>
    rw [zero_mul, Van]
    intro x
    rw [Van]
    funext a
    simp [D, Jet.series]
  | succ j ih =>
    refine Jet.test_van _ _ (semi_generated ρ ?_ ?_)
    · intro c
      apply Jet.good_of_van
      have hh := Jet.van_comp (rightHom : FreeGroup C ⋊[ρ] V →* V) (h c)
      have hd : D (inl (FreeGroup.of c))
          (fun x : FreeGroup C ⋊[ρ] V => Jet.series L (j+1) x.left) =
          (fun x : FreeGroup C ⋊[ρ] V => Jet.series L j x.left) *
          ((fun u : V => L (σ u c)) ∘ (rightHom : FreeGroup C ⋊[ρ] V →* V)) := by
        funext x
        simp only [D, mul_left, left_inl, perm, Jet.series_step, add_sub_cancel_left,
          Pi.mul_apply, Function.comp_apply, rightHom_eq_right]
      rw [hd, Nat.succ_mul, ← Nat.add_assoc]
      exact product _ _ ih hh
    · intro u
      apply Jet.good_of_van
      have hd : D (inr u) (fun x : FreeGroup C ⋊[ρ] V => Jet.series L (j+1) x.left) = 0 := by
        funext x
        simp [D]
      rw [hd]
      exact vanZero _

/-- Pour chaque lettre, les combinaisons de ses translatées par I(V)^H
sont annulées par le morphisme induit sur l'abélianisé. -/
def annihilates (B : FreeGroup C →* FreeGroup Y) (H : ℕ) : Prop :=
  ∀ c : C, ∀ z ∈ fil V H,
    extend (fun v => Additive.ofMul (Abelianization.of (B (ρ v (FreeGroup.of c))))) z = 0

include perm in
theorem gain_of_abelianization (B : FreeGroup C →* FreeGroup Y) {H j : ℕ}
    (hH : 1 ≤ H) (h : annihilates ρ B H) {g : FreeGroup C}
    (hg : g ∈ delta (FreeGroup C) j)
    (he : inl g ∈ delta (FreeGroup C ⋊[ρ] V) (j*H+1)) :
    B g ∈ delta (FreeGroup Y) (j+1) := by
  let L : C → ZR (FreeGroup Y) := fun c => (letters Y (B (FreeGroup.of c))).toAdd
  have van (c : C) : Van H (fun v => L (σ v c)) := by
    let P := extend (fun v => Additive.ofMul (Abelianization.of (B (ρ v (FreeGroup.of c)))))
    have e : extend (fun v => L (σ v c)) = (lettersAb Y).comp P := by
      apply atom_ext
      intro v
      rw [extend_atom, LinearMap.comp_apply, show P _ = _ from extend_atom _ _,
        lettersAb_of, perm]
    rw [van_iff, e]
    intro z hz
    rw [LinearMap.comp_apply, show P z = 0 from h c z hz, map_zero]
  cases H with
  | zero => omega
  | succ H =>
    have hv := Jet.van_deep (series_van ρ σ perm L van j) he
    change Jet.series L j g = Jet.series L j 1 at hv
    rw [Jet.series_one] at hv
    rw [mem_delta, Aug.diff_eq, ← hv]
    exact Jet.approx B L (fun c => letters_error _) hg

end
end XG.Grid.Review

