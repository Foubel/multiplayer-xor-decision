import EffectDef

/-!
Somme ordinaire et somme avec signe des produits d'effets binaires.
L'ordre de composition reste celui des joueurs. Le calcul distributif
s'applique à tout vecteur de l'espace et au produit vide.
-/

namespace XG.Effect
noncomputable section

open scoped InnerProductSpace
variable {k n d : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private def answers (d : ℕ) : Bool × (Fin d → Bool) ≃ (Fin (d+1) → Bool) :=
  Fin.consEquiv (fun _ => Bool)

private theorem parity_cons (b : Bool) (a : Fin d → Bool) :
    Binary.parity (answers d (b,a)) = Binary.bit b + Binary.parity a := by
  unfold Binary.parity
  rw [Fin.sum_univ_succ]
  simp [answers, Fin.consEquiv_apply]

namespace POVM
variable (M : POVM k n V) (x : Fin k → Fin n)

private def part (f : Fin d → Fin k) (a : Fin d → Bool) : V →L[ℂ] V :=
  ((List.finRange d).map (fun i => M.P (f i) (x (f i)) (a i))).prod

private def signedPart (f : Fin d → Fin k) : V →L[ℂ] V :=
  ((List.finRange d).map (fun i => M.A (f i) (x (f i)))).prod

private theorem part_cons (f : Fin (d+1) → Fin k) (b : Bool) (a : Fin d → Bool) (u : V) :
    M.part x f (answers d (b,a)) u =
      M.P (f 0) (x (f 0)) b (M.part x (f ∘ Fin.succ) a u) := by
  unfold part
  rw [List.finRange_succ]
  simp [answers, Fin.consEquiv_apply, Function.comp_def]

private theorem weighted_cons (f : Fin (d+1) → Fin k) (u : V)
    (w : (Fin (d+1) → Bool) → ℂ) (v : (Fin d → Bool) → ℂ) (c : Bool → ℂ)
    (hw : ∀ b a, w (answers d (b,a)) = c b * v a) :
    ∑ a, w a • M.part x f a u =
      c false • M.P (f 0) (x (f 0)) false (∑ a, v a • M.part x (f ∘ Fin.succ) a u) +
      c true • M.P (f 0) (x (f 0)) true (∑ a, v a • M.part x (f ∘ Fin.succ) a u) := by
  rw [← Equiv.sum_comp (answers d), Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  congr 1 <;> rw [map_sum, Finset.smul_sum] <;> apply Finset.sum_congr rfl
  all_goals
    intro a _
    rw [hw, part_cons, mul_smul, map_smul]

private theorem sum_part (f : Fin d → Fin k) (u : V) :
    ∑ a, M.part x f a u = u := by
  induction d with
  | zero => simp [part]
  | succ d ih =>
    have e := M.weighted_cons x f u (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ _ => (one_mul _).symm)
    simpa only [one_smul, ih, M.total] using e

private theorem sum_signed (f : Fin d → Fin k) (u : V) :
    ∑ a, phase (Binary.parity a) • M.part x f a u = M.signedPart x f u := by
  induction d with
  | zero => simp [part, signedPart, Binary.parity]
  | succ d ih =>
    rw [M.weighted_cons x f u _ (fun a => phase (Binary.parity a))
      (fun b => phase (Binary.bit b)) (fun b a => by rw [parity_cons, phase_add]), ih]
    have e : M.signedPart x f = M.A (f 0) (x (f 0)) * M.signedPart x (f ∘ Fin.succ) := by
      unfold signedPart
      rw [List.finRange_succ, List.map_cons, List.map_map, List.prod_cons]
      rfl
    rw [e, mul_apply_eq_comp, A, sub_apply,
      show phase (Binary.bit false) = 1 by rfl,
      show phase (Binary.bit true) = -1 by simp [Binary.bit, phase],
      one_smul, neg_one_smul, sub_eq_add_neg]

/-- Les effets joints se somment à l'identité. -/
theorem sum_project (u : V) : ∑ a, M.project x a u = u :=
  M.sum_part x id u

/-- La transformée de parité des effets joints donne le produit des
différences d'effets dans l'ordre des joueurs. -/
theorem parity_project (u : V) :
    ∑ a, phase (Binary.parity a) • M.project x a u = M.J x u :=
  M.sum_signed x id u

theorem probability_total : ∑ a, M.probability x a = 1 := by
  unfold probability
  rw [← Complex.re_sum, ← inner_sum, sum_project]
  change RCLike.re (inner ℂ M.ξ M.ξ) = 1
  rw [inner_self_eq_norm_sq, M.unit, one_pow]

theorem pass_eq (z : ZMod 2) :
    M.pass x z = (1 + (inner ℂ M.ξ (phase z • M.J x M.ξ)).re) / 2 := by
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_two, pass, ← Finset.sum_add_distrib, ← M.probability_total x, ← M.parity_project x,
      Finset.smul_sum, inner_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_smul, ← phase_add]
  have toggle : ∀ p q : ZMod 2, p + q = 0 ↔ q = p := by decide
  by_cases e : Binary.parity a = z
  · rw [ite_eq_left e, phase, ite_eq_left ((toggle _ _).mpr e), one_smul]
    rfl
  · rw [ite_eq_right e, phase, ite_eq_right (mt (toggle _ _).mp e), neg_one_smul,
      inner_neg_right, Complex.neg_re, probability, add_neg_cancel, zero_add]

end POVM
end
end XG.Effect

