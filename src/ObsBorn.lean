import Reference

/-! Equation (2.6) as an equality in ℂ, before taking real parts.
The two characters of the parity group give the normalization and
the signed sum of the joint projections in the original Hilbert space. -/
namespace XG.Ref
noncomputable section
universe u

variable {k m n d : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem expand (χ : ZMod 2 → ℂ) (h0 : χ 0 = 1)
    (hadd : ∀ a b, χ (a+b) = χ a * χ b)
    (Q : Fin d → Bool → V →L[ℂ] V) (v : V) :
    ∑ a : Fin d → Bool, χ (Binary.parity a) •
      ((List.finRange d).map fun i => Q i (a i)).prod v =
    ((List.finRange d).map fun i => Q i false + χ 1 • Q i true).prod v := by
  induction d with
  | zero => simp [Binary.parity,h0]
  | succ d ih =>
    let E : Bool × (Fin d → Bool) ≃ (Fin (d+1) → Bool) := Fin.consEquiv (fun _ => Bool)
    let R : Fin d → Bool → V →L[ℂ] V := fun i => Q i.succ
    have split (b : Bool) :
        ∑ a : Fin d → Bool, χ (Binary.parity (E (b,a))) •
          ((List.finRange (d+1)).map fun i => Q i (E (b,a) i)).prod v =
        χ (Binary.bit b) • Q 0 b
          (((List.finRange d).map fun i => R i false + χ 1 • R i true).prod v) := by
      rw [← ih R, map_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have hpar : Binary.parity (E (b,a)) = Binary.bit b + Binary.parity a := by
        unfold Binary.parity
        rw [Fin.sum_univ_succ]
        simp [E,Fin.consEquiv_apply]
      rw [hpar,hadd,mul_smul,map_smul,List.finRange_succ]
      simp [E,R,Fin.consEquiv_apply,Function.comp_def]
    rw [← Equiv.sum_comp E, Fintype.sum_prod_type, Fintype.sum_bool, add_comm, split, split]
    rw [List.finRange_succ,List.map_cons,List.map_map,List.prod_cons,mul_apply_eq_comp,
        add_apply, smul_apply]
    rw [show Binary.bit false = 0 by rfl, h0, one_smul]
    rfl

private theorem joint_inner (P : Binary.Large.Model k n V) (hp : P.Projective)
    (x : Fin k → Fin n) (a : Fin k → Bool) :
    inner ℂ P.ξ (P.vec x a) = (P.projectiveProb x a : ℂ) := by
  let Q := fun i => P.P i (x i) (a i)
  have single (i : Fin k) (v w : V) :
      inner ℂ v (Q i w) = inner ℂ (Q i v) (Q i w) := by
    calc
      _ = inner ℂ (P.P i (x i) false v + P.P i (x i) true v) (Q i w) := by rw [P.total]
      _ = _ := by
        rw [inner_add_left]
        unfold Q
        cases a i
        · rw [inner_eq_zero_symm.mp (hp.orth i (x i) w v),add_zero]
        · rw [hp.orth,zero_add]
  have joint (l : List (Fin k)) (hl : l.Nodup) (v w : V) :
      inner ℂ v ((l.map Q).prod w) =
        inner ℂ ((l.map Q).prod v) ((l.map Q).prod w) := by
    induction l generalizing v w with
    | nil => rfl
    | cons i l ih =>
      obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
      have hc : Commute (Q i) (l.map Q).prod := by
        apply Commute.list_prod_right
        intro T hT
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hT
        have ne : i ≠ j := by rintro rfl; contradiction
        exact ContinuousLinearMap.ext (P.cross i j ne _ _ _ _)
      have h (z : V) : Q i ((l.map Q).prod z) = (l.map Q).prod (Q i z) :=
        DFunLike.congr_fun hc.eq z
      rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,mul_apply_eq_comp,
        single,h w,ih hl,h v]
  change inner ℂ P.ξ (((List.finRange k).map Q).prod P.ξ) = _
  rw [joint _ (List.nodup_finRange k),inner_self_eq_norm_sq_to_K]
  simp [Binary.Large.Model.projectiveProb,Binary.Large.Model.vec,Q]

theorem born [CompleteSpace V] (M : Obs k n V) (P : Binary.Large.Model k n V)
    (hp : P.Projective) (hξ : P.ξ = M.ψ)
    (hX : ∀ i x, P.P i x false - P.P i x true = M.X i x)
    (q : Table k m n) (t : Targets m) (e : Fin m) :
    M.clause q t e = ((∑ a : Fin k → Bool, if XG.Binary.parity a = t e then
      P.projectiveProb (fun i => q i e) a else 0 : ℝ) : ℂ) := by
  let x := fun i => q i e
  have ht (i : Fin k) : P.P i (x i) false + P.P i (x i) true = 1 :=
    ContinuousLinearMap.ext (P.total i (x i))
  have norm : ∑ a, P.vec x a = P.ξ := by
    simpa [Binary.Large.Model.vec,ht] using
      expand (fun _ => 1) rfl (fun _ _ => (one_mul _).symm) (fun i => P.P i (x i)) P.ξ
  have hn : ∑ a, inner ℂ P.ξ (P.vec x a) = 1 := by
    rw [← inner_sum,norm,inner_self_eq_norm_sq_to_K,P.unit]
    simp
  have hs : ∑ a, phase (Binary.parity a) • P.vec x a = M.joint q e P.ξ := by
    simpa only [Binary.Large.Model.vec,Obs.joint,show phase 1 = -1 by simp [phase],
      neg_one_smul,← sub_eq_add_neg,hX,x] using
      expand phase phase_zero phase_add (fun i => P.P i (x i)) P.ξ
  have hsign : Obs.sign (t e) = phase (t e) := by
    have cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases cases (t e) with h | h
    · simp [h,Obs.sign,phase]
    · simp [h,Obs.sign,phase,show (1 : ZMod 2).val = 1 by decide]
  rw [Obs.clause,← hξ,hsign,← hs,
    show ∀ z : ℂ, 1/2 + 1/2*z = (1+z)/2 by intro z; ring]
  apply (div_eq_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr
  rw [← hn,Finset.smul_sum,inner_sum,← Finset.sum_add_distrib,
    Complex.ofReal_sum,mul_two,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_smul,← phase_add]
  have toggle : ∀ p q : ZMod 2, p + q = 0 ↔ q = p := by decide
  by_cases h : Binary.parity a = t e
  · rw [ite_eq_left h,phase,ite_eq_left ((toggle _ _).mpr h),one_smul,joint_inner P hp]
  · rw [ite_eq_right h,phase,ite_eq_right (mt (toggle _ _).mp h),neg_one_smul,
      inner_neg_right,add_neg_cancel,Complex.ofReal_zero,zero_add]

#print axioms born
end
end XG.Ref
