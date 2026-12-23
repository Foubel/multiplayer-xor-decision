import CycPvmUniverse
import Independence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A telescoping argument, following Telescope.lean and Xor4/Quantum.lean.
The approximation model may vary with the tolerance. -/
namespace XG.Cyclic
noncomputable section
universe u

variable {k m n r : ℕ} [NeZero r]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma inverse_error (U : V ≃ₗᵢ[ℂ] V) (z : ZMod r) (v : V) :
    ‖U⁻¹ v - root (-z) • v‖ = ‖U v - root z • v‖ := by
  rw [← U.norm_map (U⁻¹ v - root (-z) • v), map_sub, LinearIsometryEquiv.coe_inv,
    LinearIsometryEquiv.apply_symm_apply, map_smul]
  calc
    _ = ‖root (-z) • (root z • v - U v)‖ := by
      rw [smul_sub, smul_smul, ← root_add, neg_add_cancel, root_zero, one_smul]
    _ = _ := by rw [norm_smul, norm_root, one_mul, norm_sub_rev]

/-- Every fixed word has a finite error coefficient independent of the model. -/
theorem telescope (t : Targets m r) (w : FreeGroup (Fin m)) :
    ∃ L : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (U : Fin m → V ≃ₗᵢ[ℂ] V) (v : V) (δ : ℝ),
      (∀ e, ‖U e v - root (t e) • v‖ ≤ δ) →
      ‖FreeGroup.lift U w v - root (score t w).toAdd • v‖ ≤ (L:ℝ) * δ := by
  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨0, ?_⟩
    intro V _ _ U v δ hδ
    simp
  | of e =>
    refine ⟨1, ?_⟩
    intro V _ _ U v δ hδ
    simpa [score] using hδ e
  | inv_of e ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨L, ?_⟩
    intro V _ _ U v δ hδ
    rw [map_inv, map_inv, toAdd_inv, inverse_error]
    exact hL U v δ hδ
  | mul x y hx hy =>
    obtain ⟨L,hL⟩ := hx
    obtain ⟨N,hN⟩ := hy
    refine ⟨N+L, ?_⟩
    intro V _ _ U v δ hδ
    let T := FreeGroup.lift U x
    let W := FreeGroup.lift U y
    let z := (score t x).toAdd
    let s := (score t y).toAdd
    rw [map_mul, map_mul, toAdd_mul, Nat.cast_add, add_mul]
    change ‖T (W v) - root (z + s) • v‖ ≤ _
    have he : T (W v) - root (z+s) • v =
        T (W v - root s • v) + root s • (T v - root z • v) := by
      rw [map_sub, map_smul, smul_sub, sub_add_sub_cancel, smul_smul,
        mul_comm (root s), root_add]
    rw [he]
    apply (norm_add_le _ _).trans
    rw [T.norm_map, norm_smul, norm_root, one_mul]
    exact add_le_add (hN U v δ hδ) (hL U v δ hδ)

variable (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

theorem value_to_approx (hp : Law p) (h : commutingValue.{0} q t p = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (M : Play k n r V), ∀ e, M.err q t e ≤ δ := by
  have ne : (outcomes.{0} q t p).Nonempty := by
    by_contra h'
    rw [commutingValue,Set.not_nonempty_iff_eq_empty.mp h',Real.sSup_empty] at h
    exact zero_ne_one h
  have : Nonempty (Fin m) := by
    by_contra h'
    have : IsEmpty (Fin m) := not_nonempty_iff.mp h'
    simpa using hp.2
  obtain ⟨e, _, hmin⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  have he : 0 < p e := hp.1 e
  have hd : 0 < p e * δ ^ 2 / 4 := by positivity
  obtain ⟨_,⟨V,g,i,_,M,rfl⟩,hx⟩ := exists_lt_of_lt_csSup ne
    (show 1-p e*δ^2/4 < sSup (outcomes.{0} q t p) by rw [← commutingValue,h]; linarith)
  refine ⟨V,g,i,M.toPlay, ?_⟩
  intro f
  have h₁ : p f * M.fail q t f ≤ 1 - M.win q t p := by
    rw [← M.loss_total q t p hp]
    exact Finset.single_le_sum (f := fun a => p a * M.fail q t a)
      (fun a _ => mul_nonneg (hp.1 _).le (M.fail_nonneg _ _ _)) (Finset.mem_univ f)
  have h₂ := mul_le_mul_of_nonneg_right (hmin f (Finset.mem_univ _))
    (sq_nonneg (M.toPlay.err q t f))
  have hb := mul_le_mul_of_nonneg_left (M.error_bound q t f) (hp.1 f).le
  have h₃ : p e * (M.toPlay.err q t f)^2 < p e * δ^2 := by linarith
  have h₄ := lt_of_mul_lt_mul_left h₃ he.le
  nlinarith

theorem value_to_valid (hp : Law p) (h : commutingValue.{u} q t p = 1) :
    Valid q t := by
  rw [commutingValue_eq.{u,0}] at h
  intro w hw
  obtain ⟨L,hL⟩ := telescope t w
  by_contra hn
  let z := (score t w).toAdd
  have hz : root z ≠ 1 :=
    fun e => hn (congrArg Multiplicative.ofAdd (root_eq_one.mp e))
  have hr : 0 < ‖1 - root z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have hd : 0 < (L:ℝ) + 1 := by positivity
  let δ := ‖1 - root z‖ / ((L:ℝ)+1)
  have hδ : 0 < δ := div_pos hr hd
  obtain ⟨V,g,i,M,hM⟩ := value_to_approx q t p hp h δ hδ
  have hw' : FreeGroup.lift (M.joint q) w = 1 :=
    exact_eval q M.U M.cross hw _ (List.nodup_finRange k)
  have hh := hL (M.joint q) M.v δ hM
  rw [hw', LinearIsometryEquiv.coe_one, id_eq] at hh
  have hbound : ‖1 - root z‖ ≤ L*δ := by
    rw [← mul_one ‖1 - root z‖, ← M.unit, ← norm_smul, sub_smul, one_smul]
    exact hh
  have he : δ * (L+1:ℝ) = ‖1 - root z‖ := div_mul_cancel₀ _ hd.ne'
  linarith

#print axioms telescope
#print axioms value_to_approx
#print axioms value_to_valid
end
end XG.Cyclic
