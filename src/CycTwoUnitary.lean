import CycTwoSmall
import CycPvmLocal

/-! Spectral signs and the original observables of Goals.lean. At r=2
the character is exactly the binary phase. Consequently the Fourier and
binary spectral decompositions give the same operators. -/
namespace XG.Cyclic.Two
noncomputable section
universe u

variable {k m n d : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem root_phase (a : ZMod 2) : root a = XG.phase a := by
  by_cases h : a = 0
  · simp [h,XG.phase]
  have hp : (root a - 1) * (root a + 1) = 0 := by
    rw [show (root a - 1) * (root a + 1) = root a ^ 2 - 1 by ring,root_power,sub_self]
  have hn := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (mt root_eq_one.mp h))
  rw [XG.phase,ite_eq_right h]
  exact eq_neg_of_add_eq_zero_left hn

def play : XG.Play k n V ≃ Play k n 2 V where
  toFun M := ⟨M.v,M.unit,M.U,fun i x => (pow_two _).trans (M.square i x),M.cross⟩
  invFun M := ⟨M.v,M.unit,M.U,fun i x => (pow_two _).symm.trans (M.power i x),M.cross⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem pvm_operator (M : Binary.PVM k n V) (i : Fin k) (x : Fin n) (b : Bool) :
    (pvm M).P i x (bit b) = M.P i x b :=
  congrArg (M.P i x) (bit.symm_apply_apply b)

private theorem play_ext {M N : Play k n 2 V} (hv : M.v = N.v) (hU : M.U = N.U) :
    M = N := by
  cases M
  cases N
  cases hv
  cases hU
  rfl

theorem toPlay_pvm (M : Binary.PVM k n V) :
    (pvm M).toPlay = play M.toPlay := by
  refine play_ext rfl ?_
  funext i x
  apply LinearIsometryEquiv.ext
  intro u
  change weighted ((pvm M).P i x) root u = M.U i x u
  rw [weighted,sum_two,pvm_operator,pvm_operator,root_phase,root_phase]
  simp [XG.phase,M.U_apply,sub_eq_add_neg]

theorem ofPlay_play (M : XG.Play k n V) :
    PVM.ofPlay (play M) = pvm (Binary.ofPlay M) := by
  rw [← PVM.ofPlay_toPlay (pvm _),toPlay_pvm,Binary.toPlay_ofPlay]

theorem spectral (M : XG.Play k n V) (i : Fin k) (x : Fin n) (b : Bool) :
    Fourier.cut (M.U i x) (bit b) = Binary.Observable.cut (M.U i x) b := by
  change (PVM.ofPlay (play M)).P i x (bit b) = (Binary.ofPlay M).P i x b
  rw [ofPlay_play,pvm_operator]

theorem pvm_local (M : Binary.PVM k n (Space k d)) :
    (pvm M).Local ↔ Binary.Local M := by
  rw [PVM.local_iff,toPlay_pvm,Binary.local_iff]
  rfl

variable (q : Table k m n) (t : XG.Targets m) (p : Fin m → ℝ)

theorem play_error (M : XG.Play k n V) (e : Fin m) :
    (play M).err q t e = M.err q t e := by
  unfold Play.err XG.Play.err
  rw [root_phase]
  rfl

private theorem opposite_distance {a b : ZMod 2} (h : a ≠ b) :
    ‖root a - root b‖ ^ 2 = 4 := by
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rw [root_phase,root_phase]
  rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
    first | exact (h rfl).elim | norm_num [XG.phase]

/-- At modulus two the phase estimate becomes an equality, in every universe. -/
theorem error_exact {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (M : PVM k n 2 W) (e : Fin m) :
    M.toPlay.err q t e ^ 2 = 4 * M.fail q t e := by
  let x := fun i => q i e
  have H := M.project_pvm x id Function.injective_id
  change ‖M.joint x id M.ξ - root (t e) • M.ξ‖ ^ 2 = _
  rw [← asOp_apply,M.joint_weighted,← H.total_mass, PVM.fail, losingMass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_sub,map_smul,H.project_weighted,← sub_smul,norm_smul,mul_pow]
  by_cases h : ∑ i, a i = t e
  · simp [h]
  · rw [opposite_distance h,ite_eq_right h]

theorem pvm_atDim (D : ℕ) :
    PVMAtDim q t D ↔ 0 < D ∧ ∃ M : Binary.PVM k n (Space k D),
      Binary.Local M ∧ ∀ e, M.clause q t e = 1 := by
  constructor
  · rintro ⟨hd,M,hL,hM⟩
    obtain ⟨P,rfl⟩ := pvm.surjective M
    exact ⟨hd,P,(pvm_local P).mp hL,fun e => (pvm_clause q t P e).symm.trans (hM e)⟩
  · rintro ⟨hd,P,hL,hP⟩
    exact ⟨hd,pvm P,(pvm_local P).mpr hL,fun e => (pvm_clause q t P e).trans (hP e)⟩

theorem at_dim (D : ℕ) :
    AtDim q t D ↔ 0 < D ∧ ∃ M : XG.Play k n (Space k D), XG.Local M ∧
      ∀ e, M.joint q e M.v = XG.phase (t e) • M.v := by
  rw [atDim_iff,pvm_atDim,Binary.tensor_dim_iff]

theorem tensor_perfect : TensorPerfect q t ↔ XG.TensorPerfect q t :=
  exists_congr (at_dim q t)

theorem tensor_projective : TensorPerfect q t ↔ Binary.TensorPerfect q t :=
  (tensor_perfect q t).trans (Binary.tensor_iff q t).symm

/-- Goals.Play.win is one minus the weighted loss. The Born score uses
the sum of the weights in place of one, even for signed weights. -/
theorem play_score (M : XG.Play k n V) :
    (PVM.ofPlay (play M)).win q t p = (∑ e, p e) - M.loss q t p := by
  rw [ofPlay_play,pvm_win]
  unfold Binary.PVM.win XG.Play.loss
  simp_rw [Binary.PVM.clause_eq,Binary.toPlay_ofPlay,mul_sub,mul_one,← mul_div_assoc]
  rw [Finset.sum_sub_distrib]

theorem play_outcomes (hp : ∑ e, p e = 1) :
    Cyclic.outcomes.{u} q t p = XG.outcomes q t p := by
  rw [Cyclic.outcomes_eq.{u,0}]
  ext z
  constructor
  · rintro ⟨V,g,I,c,N,rfl⟩
    obtain ⟨M,hM⟩ := play.surjective N.toPlay
    refine ⟨V,g,I,c,M,?_⟩
    have H := play_score q t p M
    rw [hM,PVM.ofPlay_toPlay,hp] at H
    exact H.symm
  · rintro ⟨V,g,I,c,M,rfl⟩
    exact ⟨V,g,I,c,PVM.ofPlay (play M),by rw [play_score,hp]; rfl⟩

theorem play_value (hp : ∑ e, p e = 1) :
    Cyclic.commutingValue.{u} q t p = XG.commutingValue q t p :=
  congrArg sSup (play_outcomes q t p hp)

#print axioms root_phase
#print axioms spectral
#print axioms pvm_local
#print axioms error_exact
#print axioms pvm_atDim
#print axioms at_dim
#print axioms tensor_perfect
#print axioms tensor_projective
#print axioms play_score
#print axioms play_outcomes
#print axioms play_value

end
end XG.Cyclic.Two
