import MagZWeight
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
Le noyau du compte de a est décrit par une réunion croissante.
Le passage au quotient sert seulement à prouver que ce noyau est
contenu dans la réunion. Il n'y a pas de choix d'un ordre des lettres.
-/

namespace XG.MW.Rewriter
noncomputable section

variable {X : Type} (a : X)

/-- La conjugaison positive par a stabilise l'image de β. -/
theorem range_raised {z : FreeGroup X} (hz : z ∈ (beta a).range) :
    FreeGroup.of a * z * (FreeGroup.of a)⁻¹ ∈ (beta a).range := by
  obtain ⟨v,rfl⟩ := hz
  induction v using FreeGroup.induction_on with
  | one => simp
  | of p =>
    refine ⟨FreeGroup.of (p.1,p.2+1) * FreeGroup.of p, ?_⟩
    rw [map_mul, beta, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    change it a p.1 (p.2+1) * it a p.1 p.2 = _
    rw [it, inv_mul_cancel_right]
  | inv_of c ih =>
    simpa only [map_inv, mul_inv_rev, inv_inv, mul_assoc] using (beta a).range.inv_mem ih
  | mul x y hx hy =>
    simpa [mul_assoc] using (beta a).range.mul_mem hx hy

def stage (n : ℕ) : Subgroup (FreeGroup X) :=
  (beta a).range.comap (MulAut.conj (FreeGroup.of a ^ n)).toMonoidHom

theorem mem_stage {n : ℕ} {z : FreeGroup X} :
    z ∈ stage a n ↔ FreeGroup.of a ^ n * z * (FreeGroup.of a ^ n)⁻¹ ∈ (beta a).range :=
  Iff.rfl

theorem increasing : Monotone (stage a) := by
  apply monotone_nat_of_le_succ
  intro n z hz
  rw [mem_stage, pow_succ']
  simpa only [mul_inv_rev, mul_assoc] using range_raised a ((mem_stage a).mp hz)

def orbit : Subgroup (FreeGroup X) := ⨆ n, stage a n

theorem mem_orbit {z : FreeGroup X} : z ∈ orbit a ↔ ∃ n, z ∈ stage a n :=
  Subgroup.mem_iSup_of_directed (increasing a).directed_le

theorem shift_stage (n : ℕ) (z : FreeGroup X) :
    FreeGroup.of a * z * (FreeGroup.of a)⁻¹ ∈ stage a n ↔ z ∈ stage a (n+1) := by
  rw [mem_stage, mem_stage, pow_succ]
  simp only [mul_inv_rev, mul_assoc]

theorem other_mem {b : X} (h : b ≠ a) : FreeGroup.of b ∈ orbit a := by
  refine (mem_orbit a).mpr ⟨0, (mem_stage a).mpr ?_⟩
  rw [pow_zero, one_mul, inv_one, mul_one]
  exact ⟨FreeGroup.of (⟨b,h⟩,0), FreeGroup.lift_apply_of⟩

theorem in_normalizer (b : X) :
    FreeGroup.of b ∈ Subgroup.normalizer (orbit a : Set (FreeGroup X)) := by
  by_cases hb : b = a
  · subst b
    rw [Subgroup.mem_normalizer_iff]
    intro z
    rw [mem_orbit, mem_orbit]
    constructor
    · rintro ⟨n,hz⟩
      exact ⟨n, (shift_stage a n z).mpr (increasing a (Nat.le_succ n) hz)⟩
    · rintro ⟨n,hz⟩
      exact ⟨n+1, (shift_stage a n z).mp hz⟩
  · exact Subgroup.le_normalizer (other_mem a hb)

instance orbit_normal : (orbit a).Normal := by
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  intro x hx
  clear hx
  induction x using FreeGroup.induction_on with
  | one => exact Subgroup.one_mem _
  | of b => exact in_normalizer _ _
  | inv_of b ih => exact Subgroup.inv_mem _ ih
  | mul x y hx hy => exact Subgroup.mul_mem _ hx hy

/-- Dans le quotient, chaque lettre distincte de a disparaît. -/
theorem quotient_word (z : FreeGroup X) :
    QuotientGroup.mk' (orbit a) z =
      (QuotientGroup.mk' (orbit a) (FreeGroup.of a)) ^ count a z := by
  induction z using FreeGroup.induction_on with
  | one => simp
  | of b =>
    by_cases h : b = a
    · subst b
      rw [count_self, zpow_one]
    rw [count_other a h, zpow_zero]
    exact (QuotientGroup.eq_one_iff _).mpr (other_mem a h)
  | inv_of b ih => rw [map_inv, ih, count_inv, zpow_neg]
  | mul x y hx hy => rw [map_mul, hx, hy, count_mul, zpow_add]

theorem conjugate_of_count_zero {z : FreeGroup X} (hz : count a z = 0) :
    ∃ j : ℕ, ∃ v : FreeGroup (Y a),
      FreeGroup.of a ^ j * z * (FreeGroup.of a ^ j)⁻¹ = beta a v := by
  have he := quotient_word a z
  rw [hz, zpow_zero] at he
  obtain ⟨j,hj⟩ := (mem_orbit a).mp ((QuotientGroup.eq_one_iff z).mp he)
  obtain ⟨v,hv⟩ := (mem_stage a).mp hj
  exact ⟨j,v,hv.symm⟩

end
end XG.MW.Rewriter

