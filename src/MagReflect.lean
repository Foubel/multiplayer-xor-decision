import MagRAction
import MagRRegular

/-!
Réflexion de la filtration intégrale par l'élimination d'une lettre.
L'action sur le quotient tronqué envoie la lettre éliminée sur le
décalage, les autres sur les translations d'indice zéro. Ainsi les
commutateurs itérés agissent exactement par les translations de tous
les indices. L'évaluation sur la classe de 1 détecte alors la profondeur.
-/
namespace XG.MW
noncomputable section
open XG.Aug

namespace Reflection
variable {X : Type} (w : X → ℕ) (a : X) (N : ℕ) (ha : 0 < w a)

open Classical in
def generator (b : X) : Q (next w a) N ≃ₗ[ℤ] Q (next w a) N :=
  if h : b = a then shiftAuto w a N ha
  else regular (next w a) N (FreeGroup.of (⟨b,h⟩, 0))

def action : FreeGroup X →* (Q (next w a) N ≃ₗ[ℤ] Q (next w a) N) :=
  FreeGroup.lift (generator w a N ha)

theorem action_at :
    action w a N ha (FreeGroup.of a) = shiftAuto w a N ha := by
  rw [action, FreeGroup.lift_apply_of, generator, dite_eq_left rfl]

theorem action_other (b : {b : X // b ≠ a}) :
    action w a N ha (FreeGroup.of b.val) =
      regular (next w a) N (FreeGroup.of (b, 0)) := by
  rw [action, FreeGroup.lift_apply_of, generator, dite_eq_right b.property]

theorem action_raises (b : X) :
    Raises (w b) (action w a N ha (FreeGroup.of b)).toLinearMap := by
  by_cases h : b = a
  · subst b
    rw [action_at]
    exact shiftQ_raises w a N
  · rw [action_other w a N ha ⟨b,h⟩]
    simpa only [next, Nat.zero_mul, Nat.add_zero] using
      regular_raises (next w a) N (⟨b,h⟩, 0)

theorem action_it (b : {b : X // b ≠ a}) (n : ℕ) :
    action w a N ha (it a b n) = regular (next w a) N (FreeGroup.of (b,n)) := by
  induction n with
  | zero => exact action_other w a N ha b
  | succ n ih =>
    rw [it, map_mul, map_mul, map_mul, map_inv, map_inv, ih, action_at, shift_conj,
      shift_of, map_mul, mul_inv_cancel_right]
    rfl

theorem action_beta (v : FreeGroup (Y a)) :
    action w a N ha (beta a v) = regular (next w a) N v := by
  have he : (action w a N ha).comp (beta a) = regular (next w a) N := by
    apply FreeGroup.ext_hom
    rintro ⟨b,n⟩
    rw [MonoidHom.comp_apply, beta, FreeGroup.lift_apply_of]
    exact action_it w a N ha b n
  exact DFunLike.congr_fun he v

end Reflection
open Reflection

theorem reflects : Reflects := by
  intro X w hw a N v hv
  apply regular_detect
  rw [← action_beta w a N (hw a) v]
  exact act_trivial (action w a N (hw a)) hw (action_raises w a N (hw a)) hv _

end
end XG.MW
