import EffectMirror

/-! A uniform error estimate for an arbitrary signed refuting word.
Each mirror costs at most one clause error. -/
namespace XG.Effect
noncomputable section
open Cancel
variable {k m n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem telescope {X : Type} (f : X → V →L[ℂ] V) (v : V) (t : X → ZMod 2)
    (c : ∀ a, Contract (f a)) {δ : ℝ} (h : ∀ a, ‖f a v - phase (t a) • v‖ ≤ δ)
    (l : List X) :
    ‖(l.map f).prod v - phase (l.map t).sum • v‖ ≤ (l.length : ℝ)*δ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,mul_apply_eq_comp,
      List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    apply (tri _ (f a (phase (l.map t).sum • v)) _).trans
    apply add_le_add ((shrink (c _) _ _).trans ih)
    rw [map_smul,add_comm,phase_add,← smul_smul,← smul_sub,norm_smul,norm_phase,one_mul]
    exact h a

theorem charge (t : Targets m) (l : List (Fin m × Bool)) :
    (l.map (fun u => t u.1)).sum = (score t (FreeGroup.mk l)).toAdd := by
  induction l with
  | nil => simp [FreeGroup.lift_mk,score]
  | cons u l ih =>
    rw [show FreeGroup.mk (u::l) = FreeGroup.mk [u] * FreeGroup.mk l from rfl, map_mul,
      toAdd_mul,List.map_cons,List.sum_cons,ih]
    have hn : ∀ b : ZMod 2, -b = b := by decide
    rcases u with ⟨e,b⟩
    cases b <;> simp [score,FreeGroup.lift_mk,hn]

namespace POVM
variable (M : POVM k n V) (q : Table k m n) (t : Targets m)
variable {δ : ℝ} (l : List (Fin m × Bool))

theorem local_error (i : Fin k) (hd : 0 ≤ δ)
    (hp : ∀ e, 4 * (1 - M.pass (fun j => q j e) (t e)) ≤ δ^2)
    (hw : exactWord q (FreeGroup.mk l)) :
    ‖M.localEval q l i M.ξ - M.ξ‖ ≤ (l.length:ℝ)^2*δ := by
  have he : FreeGroup.mk (readW q l i) = 1 := by
    simpa only [FreeGroup.map.mk,readW] using hw i
  have hh (u) (hu : u ∈ readW q l i) : Mirror (M.A i) M.ξ δ u.1 := by
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hu
    exact M.mirror (fun j => q j z.1) (t z.1) i hd (hp z.1)
  have := exact_reduction _ _ _ hd (M.contract i) _ he hh
  simpa only [localEval,readW,List.length_map] using this

theorem contradiction_size (hd : 0 ≤ δ)
    (hp : ∀ e, 4 * (1 - M.pass (fun j => q j e) (t e)) ≤ δ^2)
    (hw : exactWord q (FreeGroup.mk l)) (hs : score t (FreeGroup.mk l) ≠ 1) :
    2 ≤ ((l.length:ℝ) + k*l.length^2)*δ := by
  have h₁ := telescope (fun a : Fin m × Bool => M.J (fun i => q i a.1)) M.ξ
    (fun a => t a.1) (fun _ => M.contract_J _) (fun a => M.joint_err _ _ hd (hp a.1)) l
  have c (i) : Contract (M.localEval q l i) := contract_word _ (M.contract i) _
  have h₂ := telescope (M.localEval q l) M.ξ (fun _ => 0) c
    (fun i => by simpa only [phase_zero, one_smul] using M.local_error q t l i hd hp hw)
    (List.finRange k)
  simp only [List.sum_map_zero,phase_zero,one_smul,List.length_finRange] at h₂
  have he : phase (score t (FreeGroup.mk l)).toAdd = -1 :=
    ite_eq_right fun e => hs (congrArg Multiplicative.ofAdd e)
  unfold J at h₁
  rw [charge,he,M.factor q l _ (List.nodup_finRange k),norm_sub_rev] at h₁
  have h := (tri _ _ _).trans (add_le_add h₁ h₂)
  rw [norm_sub_rev,neg_one_smul,sub_neg_eq_add,← two_smul ℂ,norm_smul,Complex.norm_ofNat,
    M.unit,mul_one] at h
  linarith

end POVM
end
end XG.Effect
