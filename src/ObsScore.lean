import Reference

/-! The exact uniform average and the equivalence of (2.7) and (2.8)
for a fixed strategy. These do not use any decision theorem. -/
namespace XG.Ref.Obs
noncomputable section
universe u

variable {k m n : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (M : Obs k n V) (q : Table k m n) (t : Targets m)

theorem isometry (i : Fin k) (x : Fin n) (v : V) :
    ‖M.X i x v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), M.adj, ← mul_apply_eq_comp,
    M.sq, one_apply_eq_self, inner_self_eq_norm_sq]

theorem normalized (e : Fin m) :
    ‖sign (t e) • M.joint q e M.ψ‖ = 1 := by
  have P (l : List (Fin k)) :
      ‖((l.map (fun i => M.X i (q i e))).prod) M.ψ‖ = 1 := by
    induction l with
    | nil => exact M.unit
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, M.isometry, ih]
  rw [norm_smul, sign, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact P _

theorem score_average (hm : 0 < m) :
    M.score q t = ∑ e, (m : ℂ)⁻¹ * M.clause q t e := by
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold score clause
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
  field_simp

/-- Uniform average one is equivalent to the simultaneous signed +1
eigenvector equations, in every universe. -/
theorem eq_one_iff (hm : 0 < m) :
    M.score q t = 1 ↔ M.perfect q t := by
  have h : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  let a := fun e => sign (t e) • M.joint q e M.ψ
  let z := fun e => inner ℂ M.ψ (a e)
  constructor
  · intro H
    change 1/2 + (1 / (2 * (m : ℂ))) * ∑ e, z e = 1 at H
    have hz : (∑ e, z e) = (m : ℂ) := by
      field_simp at H
      linear_combination H
    have re : (∑ e, (z e).re) = (m : ℝ) := by
      rw [← Complex.re_sum, hz]
      simp
    have each (e : Fin m) : ‖M.ψ - a e‖ ^ 2 = 1 - 2 * (z e).re + 1 := by
      rw [norm_sub_sq (𝕜 := ℂ), M.unit, show ‖a e‖ = 1 from M.normalized q t e, one_pow]
      rfl
    have zero : ∑ e, ‖M.ψ - a e‖ ^ 2 = 0 := by
      simp_rw [each]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, re]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    intro e
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp zero e
      (Finset.mem_univ e)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  · intro H
    have A (e : Fin m) : inner ℂ M.ψ (sign (t e) • M.joint q e M.ψ) = 1 := by
      rw [H e, inner_self_eq_norm_sq_to_K, M.unit]
      simp
    unfold score
    simp_rw [A]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

end
end XG.Ref.Obs
