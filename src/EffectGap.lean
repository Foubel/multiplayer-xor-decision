import EffectWord

/-! In particular the converse at value one holds for all binary POVMs.
Only cross-player commutation and contraction estimates are used. -/
namespace XG.Effect
noncomputable section
variable {k m n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def coefficient (k d : ℕ) : ℝ := d + (k:ℝ) * d^2

namespace POVM
variable (M : POVM k n V) (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

def fail (e : Fin m) : ℝ := 1 - M.pass (fun i => q i e) (t e)

theorem fail_nonneg (e : Fin m) : 0 ≤ M.fail q t e := sub_nonneg.mpr (M.pass_le _ _)

theorem fail_total (hp : Law p) :
    ∑ e, p e * M.fail q t e = 1 - M.win q t p := by
  simp only [fail,mul_sub,mul_one,Finset.sum_sub_distrib,hp.2,win]

theorem win_le (hp : Law p) : M.win q t p ≤ 1 := by
  apply sub_nonneg.mp
  rw [← M.fail_total q t p hp]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 _).le (M.fail_nonneg _ _ i)

theorem refutation_error (hp : Law p) (l : List (Fin m × Bool))
    (hw : exactWord q (FreeGroup.mk l)) (hs : score t (FreeGroup.mk l) ≠ 1) :
    ∃ e, 1 ≤ (coefficient k l.length)^2 * M.fail q t e := by
  have : Nonempty (Fin m) := by
    by_contra he
    have : IsEmpty (Fin m) := not_nonempty_iff.mp he
    simpa using hp.2
  obtain ⟨e,_,he⟩ := Finset.exists_max_image Finset.univ (M.fail q t) Finset.univ_nonempty
  have h : 0 ≤ 4 * M.fail q t e := mul_nonneg (by norm_num) (M.fail_nonneg _ _ _)
  have hc : 2 ≤ coefficient k l.length * Real.sqrt (4 * M.fail q t e) := by
    apply M.contradiction_size q t l (Real.sqrt_nonneg _) _ hw hs
    intro f
    rw [Real.sq_sqrt h]
    exact mul_le_mul_of_nonneg_left (he f (Finset.mem_univ _)) (by norm_num)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hc 2
  rw [mul_pow,Real.sq_sqrt h] at hh
  exact ⟨e,by linarith⟩

theorem win_gap (hp : Law p) {d : ℕ} (h : Search.Refuted q t d)
    {μ : ℝ} (hm : ∀ i, μ ≤ p i) :
    M.win q t p ≤ 1 - μ / (coefficient k d)^2 := by
  obtain ⟨a,hw,hs⟩ := h
  obtain ⟨e,he⟩ := M.refutation_error q t p hp (List.ofFn a) hw hs
  rw [List.length_ofFn] at he
  have nn : coefficient k d ≠ 0 := by intro he'; norm_num [he'] at he
  have h₁ : μ / (coefficient k d)^2 ≤ p e * M.fail q t e := by
    apply (div_le_iff₀ (sq_pos_of_ne_zero nn)).mpr
    linarith only [hm e,mul_le_mul_of_nonneg_left he (hp.1 e).le]
  have h₂ : μ / (coefficient k d)^2 ≤ ∑ j, p j * M.fail q t j :=
    h₁.trans (Finset.single_le_sum (f := fun a => p a * M.fail q t a)
      (fun a _ => mul_nonneg (hp.1 _).le (M.fail_nonneg _ _ _)) (Finset.mem_univ _))
  rw [M.fail_total q t p hp] at h₂
  linarith

end POVM

variable (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

theorem nonempty : (outcomes q t p).Nonempty :=
  (Binary.outcomes_nonempty q t p).mono (subset q t p)

theorem bounded (hp : Law p) : ∀ z ∈ outcomes q t p, z ≤ 1 := by
  rintro _ ⟨_,_,_,_,M,rfl⟩
  exact M.win_le q t p hp

theorem refuted_gap (hp : Law p) {d : ℕ} (h : Search.Refuted q t d)
    {μ : ℝ} (hm : ∀ i, μ ≤ p i) :
    commutingValue q t p ≤ 1 - μ / (coefficient k d)^2 := by
  apply csSup_le (nonempty q t p)
  rintro _ ⟨_,_,_,_,M,rfl⟩
  exact M.win_gap q t p hp h hm

end
end XG.Effect
