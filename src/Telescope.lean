import Goals
import Independence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Necessity at the supremum. Adapted from the four-player argument in
Xor4.Quantum, with words in the free group itself and arbitrary player count. -/
namespace XG
noncomputable section
variable {k m n : ℕ}

@[simp] theorem phase_zero : phase 0 = 1 := ite_eq_left rfl

theorem phase_add (a b : ZMod 2) : phase (a+b) = phase a * phase b := by
  have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h : (1:ZMod 2) + 1 = 0 := by decide
  rcases two a with rfl|rfl <;> rcases two b with rfl|rfl <;> simp [h, phase]

@[simp] theorem norm_phase (a : ZMod 2) : ‖phase a‖ = 1 := by
  unfold phase
  split <;> simp

theorem phase_eq_one {a : ZMod 2} : phase a = 1 ↔ a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · simp [phase, ha, show (-1:ℂ) ≠ 1 by norm_num]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma inverse_error (U : V ≃ₗᵢ[ℂ] V) (z : ZMod 2) (v : V) :
    ‖U⁻¹ v - phase (-z) • v‖ = ‖U v - phase z • v‖ := by
  rw [← U.norm_map (U⁻¹ v - phase (-z) • v), map_sub, LinearIsometryEquiv.coe_inv,
    LinearIsometryEquiv.apply_symm_apply, map_smul]
  calc
    _ = ‖phase (-z) • (phase z • v - U v)‖ := by
      rw [smul_sub, smul_smul, ← phase_add, neg_add_cancel, phase_zero, one_smul]
    _ = _ := by rw [norm_smul, norm_phase, one_mul, norm_sub_rev]

/-- Every fixed word has a finite error coefficient independent of the model. -/
theorem telescope (t : Targets m) (w : FreeGroup (Fin m)) :
    ∃ L : ℕ, ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (U : Fin m → V ≃ₗᵢ[ℂ] V) (v : V) (δ : ℝ),
      (∀ e, ‖U e v - phase (t e) • v‖ ≤ δ) →
      ‖FreeGroup.lift U w v - phase (score t w).toAdd • v‖ ≤ (L:ℝ) * δ := by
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
    change ‖T (W v) - phase (z + s) • v‖ ≤ _
    have he : T (W v) - phase (z+s) • v =
        T (W v - phase s • v) + phase s • (T v - phase z • v) := by
      rw [map_sub, map_smul, smul_sub, sub_add_sub_cancel, smul_smul,
        mul_comm (phase s), phase_add]
    rw [he]
    apply (norm_add_le _ _).trans
    rw [T.norm_map, norm_smul, norm_phase, one_mul]
    exact add_le_add (hN U v δ hδ) (hL U v δ hδ)

variable (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

theorem Play.loss_nonneg (M : Play k n V) (hp : Law p) : 0 ≤ M.loss q t p :=
  Finset.sum_nonneg fun e _ => div_nonneg
    (mul_nonneg (hp.1 e).le (sq_nonneg _)) (by norm_num)

theorem upper (hp : Law p) : ∀ x ∈ outcomes q t p, x ≤ 1 := by
  rintro _ ⟨V,_,_,_,M,rfl⟩
  exact sub_le_self _ (M.loss_nonneg q t p hp)

theorem tensor_to_value (hp : Law p) (h : TensorPerfect q t) :
    commutingValue q t p = 1 := by
  obtain ⟨d,hd,M,_,hM⟩ := h
  have h₁ : 1 ∈ outcomes q t p := by
    refine ⟨Space k d, inferInstance, inferInstance, inferInstance, M, ?_⟩
    simp [Play.win, Play.loss, Play.err, hM]
  exact le_antisymm (Real.sSup_le (upper q t p hp) zero_le_one)
    (le_csSup ⟨1,upper q t p hp⟩ h₁)

theorem value_to_approx (hp : Law p) (h : commutingValue q t p = 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
      (M : Play k n V), ∀ e, M.err q t e ≤ δ := by
  have ne : (outcomes q t p).Nonempty := by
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
    (show 1-p e*δ^2/4 < sSup (outcomes q t p) by rw [← commutingValue,h]; linarith)
  refine ⟨V,g,i,M, ?_⟩
  intro f
  have h₁ : p f * (M.err q t f)^2 / 4 ≤ M.loss q t p :=
    Finset.single_le_sum (f := fun a => p a * (M.err q t a)^2 / 4)
      (fun a _ => div_nonneg (mul_nonneg (hp.1 _).le (sq_nonneg _)) (by norm_num))
      (Finset.mem_univ f)
  have h₂ := mul_le_mul_of_nonneg_right (hmin f (Finset.mem_univ _))
    (sq_nonneg (M.err q t f))
  unfold Play.win at hx
  have h₃ : p e * (M.err q t f)^2 < p e * δ^2 := by linarith
  have h₄ := lt_of_mul_lt_mul_left h₃ he.le
  nlinarith

theorem value_to_valid (hp : Law p) (h : commutingValue q t p = 1) :
    Valid q t := by
  intro w hw
  obtain ⟨L,hL⟩ := telescope t w
  by_contra hn
  let z := (score t w).toAdd
  have hz : phase z ≠ 1 :=
    fun e => hn (congrArg Multiplicative.ofAdd (phase_eq_one.mp e))
  have hr : 0 < ‖1 - phase z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  have hd : 0 < (L:ℝ) + 1 := by positivity
  let δ := ‖1 - phase z‖ / ((L:ℝ)+1)
  have hδ : 0 < δ := div_pos hr hd
  obtain ⟨V,g,i,M,hM⟩ := value_to_approx q t p hp h δ hδ
  have hw' : FreeGroup.lift (M.joint q) w = 1 :=
    exact_eval q M.U M.cross hw _ (List.nodup_finRange k)
  have hh := hL (M.joint q) M.v δ hM
  rw [hw', LinearIsometryEquiv.coe_one, id_eq] at hh
  have hbound : ‖1 - phase z‖ ≤ L*δ := by
    rw [← mul_one ‖1 - phase z‖, ← M.unit, ← norm_smul, sub_smul, one_smul]
    exact hh
  have he : δ * (L+1:ℝ) = ‖1 - phase z‖ := div_mul_cancel₀ _ hd.ne'
  linarith

end
end XG
