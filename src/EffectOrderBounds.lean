import EffectDef

/-!
Les effets d'une mesure binaire sont compris entre 0 et 1 pour l'ordre
des formes quadratiques. La positivité en u − E u donne la majoration
‖E u‖² ≤ Re ⟪u,E u⟫. Cela suffit à rendre contractante l'observable
signée, sans complétude ni calcul fonctionnel.
-/
namespace XG.Effect
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

namespace Order

structure UnitEffect (E : V →L[ℂ] V) : Prop where
  adj : Herm E
  lower : Pos E
  upper : ∀ u, (inner ℂ u (E u)).re ≤ ‖u‖^2

theorem re_self (u : V) : (inner ℂ u u).re = ‖u‖^2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) u

variable {E : V →L[ℂ] V}

theorem of_contract (e : Herm E) (p : Pos E) (c : Contract E) : UnitEffect E := by
  refine ⟨e, p, ?_⟩
  intro u
  calc
    _ ≤ ‖inner ℂ u (E u)‖ := Complex.re_le_norm _
    _ ≤ ‖u‖ * ‖E u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left (c u) (norm_nonneg _)
    _ = _ := (pow_two _).symm

theorem UnitEffect.square (h : UnitEffect E) (u : V) :
    ‖E u‖^2 ≤ (inner ℂ u (E u)).re := by
  have p := h.lower (u - E u)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← h.adj u (E u),
    Complex.sub_re, Complex.sub_re, Complex.sub_re, re_self] at p
  linarith only [p, h.upper (E u)]

theorem UnitEffect.contract (h : UnitEffect E) : Contract E := by
  intro u
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((h.square u).trans (h.upper u))

def signed (E : V →L[ℂ] V) : V →L[ℂ] V := (E+E) - 1

theorem signed_apply (E : V →L[ℂ] V) (u : V) : signed E u = E u + E u - u := rfl

theorem UnitEffect.signed_square (h : UnitEffect E) (u : V) :
    ‖signed E u‖^2 = ‖u‖^2 - 4 * ((inner ℂ u (E u)).re - ‖E u‖^2) := by
  rw [← re_self, signed_apply]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    Complex.add_re, Complex.sub_re, re_self, h.adj u u]
  ring

theorem UnitEffect.signed_contract (h : UnitEffect E) : Contract (signed E) := by
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [h.signed_square]
  exact sub_le_self _ (mul_nonneg (by norm_num) (sub_nonneg.mpr (h.square u)))

end Order

namespace POVM
open XG.Effect.Order
variable {k n : ℕ} (M : POVM k n V)

theorem unitEffect (i : Fin k) (x : Fin n) (b : Bool) : UnitEffect (M.P i x b) := by
  refine ⟨M.adj i x b, M.pos i x b, ?_⟩
  intro u
  have he := congrArg (fun v => (inner ℂ u v).re) (M.total i x u)
  change (inner ℂ u (M.P i x false u + M.P i x true u)).re = (inner ℂ u u).re at he
  rw [inner_add_right, Complex.add_re, re_self] at he
  cases b
  · linarith only [he, M.pos i x true u]
  · linarith only [he, M.pos i x false u]

theorem contract (i : Fin k) (x : Fin n) : Contract (M.A i x) := by
  intro u
  have he : M.A i x u = signed (M.P i x false) u := by
    rw [A, sub_apply, signed_apply, add_sub_assoc]
    have ht := eq_sub_of_add_eq' (M.total i x u)
    rw [ht]
    abel
  rw [he]
  exact (M.unitEffect i x false).signed_contract u

end POVM
end
end XG.Effect
