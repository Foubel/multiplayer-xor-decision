import PvmBridge
import Search

/-!
Contrôle quantitatif au supremum. Un mot de réfutation de longueur d
oblige toute stratégie à perdre une masse au moins égale au plus petit
poids des clauses divisé par d². Aucune hypothèse de compacité ni de
dimension commune pour les stratégies.
-/
namespace XG.Binary
noncomputable section

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

def trivialPlay : Play k n ℂ where
  v := 1
  unit := norm_one
  U _ _ := 1
  square _ _ := one_mul _
  cross _ _ _ _ _ := Commute.one_left _

theorem outcomes_nonempty : (outcomes q t p).Nonempty :=
  ⟨_,ℂ,inferInstance,inferInstance,inferInstance,ofPlay trivialPlay,rfl⟩

theorem outcomes_range (hp : Law p) :
    outcomes q t p ⊆ Set.Icc (0:ℝ) 1 := by
  rintro z ⟨V,g,i,c,M,rfl⟩
  refine ⟨?_,?_⟩
  · apply Finset.sum_nonneg
    intro e _
    apply mul_nonneg (hp.1 _).le
    apply Finset.sum_nonneg
    intro a _
    exact ite_nonneg (M.probability_nonneg q e a) le_rfl
  · rw [M.win_eq q t p hp]
    exact sub_le_self _ (M.toPlay.loss_nonneg q t p hp)

theorem value_range (hp : Law p) : commutingValue q t p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨z,hz⟩ := outcomes_nonempty q t p
  have up : ∀ x ∈ outcomes q t p, x ≤ 1 := fun _ h => (outcomes_range q t p hp h).2
  exact ⟨(outcomes_range q t p hp hz).1.trans (le_csSup ⟨1,up⟩ hz),
    csSup_le ⟨z,hz⟩ up⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : Play k n V)

private theorem norm_prod (U W : V ≃ₗᵢ[ℂ] V) (a b : ZMod 2) :
    ‖(U * W) M.v - phase (a+b) • M.v‖ ≤
      ‖U M.v - phase a • M.v‖ + ‖W M.v - phase b • M.v‖ := by
  have he : (U * W) M.v - phase (a+b) • M.v =
      U (W M.v - phase b • M.v) + phase b • (U M.v - phase a • M.v) := by
    change U (W M.v) - _ = _
    rw [map_sub,map_smul,smul_sub,sub_add_sub_cancel,smul_smul,mul_comm (phase b),phase_add]
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [U.norm_map,norm_smul,norm_phase,one_mul,add_comm]

theorem telescope_list (δ : ℝ) (h : ∀ e, M.err q t e ≤ δ) (l : List (Fin m × Bool)) :
    ‖FreeGroup.lift (M.joint q) (FreeGroup.mk l) M.v -
      phase (score t (FreeGroup.mk l)).toAdd • M.v‖ ≤ (l.length : ℝ) * δ := by
  induction l with
  | nil => simp [FreeGroup.lift_mk,score]
  | cons u l ih =>
    rw [show FreeGroup.mk (u::l) = FreeGroup.mk [u] * FreeGroup.mk l from rfl, map_mul,
      map_mul,toAdd_mul,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ δ]
    refine (norm_prod M _ _ _ _).trans (add_le_add ?_ ih)
    rcases u with ⟨e,b⟩
    cases b
    · have he := (inverse_error (M.joint q e) (t e) M.v).le.trans (h e)
      simpa [FreeGroup.lift_mk,score] using he
    · simpa [FreeGroup.lift_mk,score,Play.err] using h e

theorem err_large (hp : Law p) (l : List (Fin m × Bool))
    (hw : exactWord q (FreeGroup.mk l)) (hs : score t (FreeGroup.mk l) ≠ 1) :
    ∃ e, 2 ≤ (l.length : ℝ) * M.err q t e := by
  have : Nonempty (Fin m) := by
    by_contra h'
    have : IsEmpty (Fin m) := not_nonempty_iff.mp h'
    simpa using hp.2
  obtain ⟨e,_,h⟩ := Finset.exists_max_image Finset.univ (M.err q t) Finset.univ_nonempty
  have H := telescope_list q t M _ (fun j => h j (Finset.mem_univ _)) l
  have ev : FreeGroup.lift (M.joint q) (FreeGroup.mk l) = 1 :=
    exact_eval q M.U M.cross hw _ (List.nodup_finRange k)
  have he : phase (score t (FreeGroup.mk l)).toAdd = -1 :=
    ite_eq_right fun h => hs (congrArg Multiplicative.ofAdd h)
  rw [ev,LinearIsometryEquiv.coe_one,id_eq,he,neg_one_smul,sub_neg_eq_add,← two_smul ℂ,
    norm_smul,Complex.norm_ofNat,M.unit,mul_one] at H
  exact ⟨e,H⟩

theorem loss_gap (hp : Law p) (l : List (Fin m × Bool))
    (hw : exactWord q (FreeGroup.mk l)) (hs : score t (FreeGroup.mk l) ≠ 1)
    {μ : ℝ} (hμ : ∀ i, μ ≤ p i) :
    μ / (l.length : ℝ)^2 ≤ M.loss q t p := by
  obtain ⟨e,he⟩ := err_large q t p M hp l hw hs
  have hd : 0 < (l.length : ℝ) := by
    have hn : (l.length : ℝ) ≠ 0 := by
      intro h
      rw [h,zero_mul] at he
      norm_num at he
    exact lt_of_le_of_ne (by positivity) hn.symm
  have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) he 2
  rw [mul_pow] at H
  have H' := mul_le_mul_of_nonneg_left H (hp.1 e).le
  have h : μ / (l.length : ℝ)^2 ≤ p e * (M.err q t e)^2 / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    linarith [hμ e]
  exact h.trans (Finset.single_le_sum (f := fun a => p a * (M.err q t a)^2 / 4)
    (fun a _ => div_nonneg (mul_nonneg (hp.1 _).le (sq_nonneg _)) (by norm_num))
    (Finset.mem_univ e))

/-- Borne uniforme sur toutes les stratégies commutantes du jeu, en fonction
de la longueur déclarée du certificat et d'un minorant des poids. -/
theorem refuted_gap (hp : Law p) {d : ℕ} (h : Search.Refuted q t d)
    {μ : ℝ} (hμ : ∀ i, μ ≤ p i) :
    0 < d ∧ commutingValue q t p ≤ 1 - μ / (d:ℝ)^2 := by
  obtain ⟨a,hw,hs⟩ := h
  constructor
  · obtain ⟨e,he⟩ := err_large q t p trivialPlay hp _ hw hs
    rw [List.length_ofFn] at he
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at he
    norm_num at he
  · apply csSup_le (outcomes_nonempty q t p)
    rintro z ⟨V,g,i,c,M,rfl⟩
    rw [M.win_eq q t p hp,Play.win]
    have hl := loss_gap q t p M.toPlay hp _ hw hs hμ
    rw [List.length_ofFn] at hl
    exact sub_le_sub_left hl _

/-- Nécessité au supremum, obtenue directement à partir de la borne. -/
theorem value_to_valid (hp : Law p) (h : commutingValue q t p = 1) : Valid q t := by
  by_contra h'
  obtain ⟨d,hd⟩ := (Search.refuted_iff q t).mpr h'
  have : Nonempty (Fin m) := by
    by_contra ne
    have : IsEmpty (Fin m) := not_nonempty_iff.mp ne
    simpa using hp.2
  obtain ⟨e,_,hmin⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  obtain ⟨hpos,hgap⟩ := refuted_gap q t p hp hd (fun j => hmin j (Finset.mem_univ _))
  have pos : 0 < p e / (d:ℝ)^2 := div_pos (hp.1 _) (by positivity)
  linarith

#print axioms XG.Binary.outcomes_nonempty
#print axioms XG.Binary.value_range
#print axioms XG.Binary.refuted_gap
#print axioms XG.Binary.value_to_valid

end
end XG.Binary
