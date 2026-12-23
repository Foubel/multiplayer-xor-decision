import CycPvmWeighted

/-! Spectral projections of an isometry of period dividing r. Character
orthogonality is over the additive cyclic group, including composite r. -/
namespace XG.Cyclic.Fourier
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {r : ℕ} [NeZero r]

theorem root_sum (b : ZMod r) :
    ∑ a, root (a * b) = if b = 0 then (r : ℂ) else 0 := by
  simpa only [ZMod.card,apply_ite Nat.cast,Nat.cast_zero] using
    AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar r)

def cut (U : V ≃ₗᵢ[ℂ] V) (a : ZMod r) : V →L[ℂ] V :=
  (r : ℂ)⁻¹ • ∑ z : ZMod r, root (z * -a) • asOp (U ^ z.val)

variable (U : V ≃ₗᵢ[ℂ] V)

theorem cut_apply (a : ZMod r) (v : V) :
    cut U a v = (r : ℂ)⁻¹ • ∑ z : ZMod r, root (z * -a) • (U ^ z.val) v := by
  simp only [cut,smul_apply,sum_apply,asOp_apply]

private theorem cast_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)

theorem total : ∑ a : ZMod r, cut U a = 1 := by
  have swap (a z : ZMod r) : z * -a = a * -z := by rw [mul_neg,mul_neg,mul_comm]
  unfold cut
  rw [← Finset.smul_sum,Finset.sum_comm]
  simp only [swap,← Finset.sum_smul,root_sum,neg_eq_zero]
  rw [Finset.sum_eq_single (0 : ZMod r)]
  · rw [ite_eq_left rfl,ZMod.val_zero,pow_zero,map_one,smul_smul,
      inv_mul_cancel₀ cast_ne,one_smul]
  · intro j _ hj
    rw [ite_eq_right hj,zero_smul]
  · simp

theorem decompose (v : V) : ∑ a : ZMod r, cut U a v = v := by
  rw [← sum_apply,total,one_apply_eq_self]

theorem pow_succ_val (hu : U ^ r = 1) (z : ZMod r) :
    U ^ (z+1).val = U * U ^ z.val := by
  rw [← pow_succ']
  apply pow_eq_pow_of_modEq _ hu
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_one,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

private theorem compose_apply (A B : V ≃ₗᵢ[ℂ] V) (x : V) : (A * B) x = A (B x) := rfl

private theorem char_shift (a z : ZMod r) :
    root (z * -a) = root a * root ((z+1)* -a) := by
  rw [← root_add,add_mul,one_mul,add_comm a,add_assoc,neg_add_cancel,add_zero]

private theorem shift (hu : U ^ r = 1) (a z : ZMod r) (v : V) :
    U (root (z * -a) • (U ^ z.val) v) =
      root a • root ((z+1) * -a) • (U ^ (z+1).val) v := by
  rw [map_smul,smul_smul,pow_succ_val U hu,compose_apply,char_shift a z]

theorem eigen (hu : U ^ r = 1) (a : ZMod r) (v : V) :
    U (cut U a v) = root a • cut U a v := by
  have he : (∑ z : ZMod r, U (root (z * -a) • (U ^ z.val) v)) =
      ∑ z : ZMod r, root a • root (z * -a) • (U ^ z.val) v :=
    Fintype.sum_equiv (Equiv.addRight (1 : ZMod r)) _ _ (fun z => shift U hu a z v)
  rw [cut_apply,map_smul,smul_comm (root a),map_sum,Finset.smul_sum (r := root a),he]

private theorem pow_eigen {v : V} {b : ZMod r} (h : U v = root b • v) (i : ℕ) :
    (U ^ i) v = (root b ^ i) • v := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,compose_apply,h,map_smul,ih,smul_smul,pow_succ']

theorem on_eigen {v : V} {b : ZMod r} (h : U v = root b • v) (a : ZMod r) :
    cut U a v = if a = b then v else 0 := by
  have e (z : ZMod r) :
      root (z * -a) • (U ^ z.val) v = root (z * (b-a)) • v := by
    rw [pow_eigen U h,smul_smul,← root_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val,
      ← root_add,← mul_add,add_comm (-a),sub_eq_add_neg]
  rw [cut_apply]
  simp_rw [e]
  rw [← Finset.sum_smul,root_sum]
  by_cases hab : a = b
  · rw [ite_eq_left hab,ite_eq_left (sub_eq_zero.mpr hab.symm),smul_smul,inv_mul_cancel₀ cast_ne,one_smul]
  · rw [ite_eq_right hab,ite_eq_right (sub_ne_zero.mpr (Ne.symm hab)),zero_smul,smul_zero]

private theorem root_conj (a : ZMod r) : starRingEnd ℂ (root a) = root (-a) := by
  change starRingEnd ℂ (ZMod.toCircle a : ℂ) = (ZMod.toCircle (-a) : ℂ)
  rw [← Circle.coe_inv_eq_conj,AddChar.map_neg_eq_inv]

theorem orthogonal (hu : U ^ r = 1) {a b : ZMod r} (h : a ≠ b) (v w : V) :
    inner ℂ (cut U a v) (cut U b w) = 0 := by
  have H := U.inner_map_map (cut U a v) (cut U b w)
  rw [eigen U hu,eigen U hu,inner_smul_left,inner_smul_right,root_conj,
    ← mul_assoc,← root_add] at H
  by_contra hn
  have hh := root_eq_one.mp (mul_right_cancel₀ hn (H.trans (one_mul _).symm))
  exact h (neg_add_eq_zero.mp hh)

theorem pvm (hu : U ^ r = 1) : Projections (cut U (r := r)) where
  adj a x y := by
    calc
      _ = ∑ b : ZMod r, inner ℂ (cut U a x) (cut U b y) := by
        rw [← inner_sum,decompose]
      _ = inner ℂ (cut U a x) (cut U a y) := by
        rw [Finset.sum_eq_single a]
        · intro b _ h; exact orthogonal U hu (Ne.symm h) _ _
        · simp
      _ = ∑ b : ZMod r, inner ℂ (cut U b x) (cut U a y) := by
        rw [Finset.sum_eq_single a]
        · intro b _ h; exact orthogonal U hu h _ _
        · simp
      _ = _ := by rw [← sum_inner,decompose]
  pair a b := by
    apply ContinuousLinearMap.ext
    intro x
    rw [mul_apply_eq_comp,on_eigen U (eigen U hu b x)]
    by_cases h : a = b <;> simp [h]
  unit := total _

theorem commute {W : V ≃ₗᵢ[ℂ] V} (h : Commute U W) (a b : ZMod r) :
    Commute (cut U a) (cut W b) := by
  unfold cut
  apply Commute.smul_left
  apply Commute.smul_right
  apply Commute.sum_left
  intro i _
  apply Commute.sum_right
  intro j _
  exact (((h.pow_pow i.val j.val).map asOp).smul_left _).smul_right _

theorem recover (hu : U ^ r = 1) :
    weighted (cut U (r := r)) root = asOp U := by
  apply ContinuousLinearMap.ext
  intro v
  rw [asOp_apply,← decompose (r := r) U v,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a _ =>
    ((pvm U hu).weighted_project root a v).trans (eigen U hu a v).symm

#print axioms pvm
#print axioms recover

end
end XG.Cyclic.Fourier
