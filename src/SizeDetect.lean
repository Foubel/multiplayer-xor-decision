import CostTest
import TruncFinite

/-! The same precision as in the modular matrix test gives a finite
detector. No basis over the rationals needs to be computed. -/
namespace XG.Size
noncomputable section
open RightDiff Aug RatPoly
variable {k m n s b : ℕ}

theorem mod_van {G : Type} [Group G] {f : G → ℤ} {g : G}
    (h : Van s f) (hg : g ∈ FinDet.cong G s b) :
    (f g : ZMod b) = (f 1 : ZMod b) := by
  obtain ⟨y,hy⟩ := hg
  have he := (van_iff _ _).mp h _ hy
  rw [map_sub,map_nsmul,sub_eq_zero,Aug.diff_eq,← atom_one,map_sub,extend_atom,extend_atom] at he
  rw [← sub_eq_zero, ← Int.cast_sub, he, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul]

theorem mod_feature (q : Table k m n) (u : Fin k → Pattern n s) (w : FreeGroup (Fin m))
    (hw : ∀ i, FreeGroup.map (q i) w ∈ FinDet.cong _ (s+1) b) :
    (featurePoly q u w : ZMod b) = (featurePoly q u 1 : ZMod b) := by
  simp only [featurePoly, Int.cast_prod, map_one]
  refine Finset.prod_congr rfl fun i _ =>
    mod_van (van_of_le (subcount_van _) (Nat.succ_le_succ (u i).property)) (hw i)

theorem mod_gram (q : Table k m n) (x : Ind k m s → ℤ)
    (hx : ∀ u : Fin k → Pattern n s, ∑ j, (x j : ZMod b) *
      (feature q s u ((cols k m s).get j) : ZMod b) = 0) :
    ∀ i, ∑ j, (x j : ZMod b) * (gram q s j i : ZMod b) = 0 := by
  let _ := patternFT n s
  intro i
  simp only [Gram.factor,Int.cast_sum,Int.cast_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro u _
  simp_rw [← mul_assoc, ← Finset.sum_mul, hx, zero_mul]

theorem val_cast_bit (hb : 0 < b) (z : ℤ) :
    (((z : ZMod (2^b)).val : ℕ) : ZMod 2) = z := by
  let π := ZMod.castHom (dvd_pow_self 2 hb.ne') (ZMod 2)
  have he : π (z : ZMod (2^b)) = (z : ZMod 2) := map_intCast π z
  rw [ZMod.castHom_apply,ZMod.cast_eq_val] at he
  exact he

theorem detects_at (q : Table k m n) (t : Targets m) (h : ModTest q t s)
    (w : FreeGroup (Fin m))
    (hw : ∀ i, FreeGroup.map (q i) w ∈ FinDet.cong _ (s+1) (2 ^ budget k m s)) :
    score t w = 1 := by
  let b := 2 ^ budget k m s
  obtain ⟨x,hx⟩ := word_interpolate k s w
  have fit (u : Fin k → Pattern n s) : ∑ j, (x j : ZMod b) *
      (feature q s u ((cols k m s).get j) : ZMod b) = 0 := by
    have H := hx (featurePoly q u) (weaken (featurePoly_van q u))
    simp only [featurePoly_pos, zsmul_eq_mul, Int.cast_id] at H
    have e := congrArg (Int.cast : ℤ → ZMod b) H
    rw [Int.cast_sub,mod_feature q u w hw,sub_self] at e
    simpa only [Int.cast_sum,Int.cast_mul] using e
  have hbit := h (fun j => (x j : ZMod b)) (mod_gram q x fit)
  simp only [val_cast_bit (budget_pos k m s),labels] at hbit
  have he := hx (fun g => (score t g).toAdd) (van_of_le (score_van t)
      (by unfold colDepth; omega))
  simp only [score_rpos,zsmul_eq_mul,map_one,toAdd_one,sub_zero] at he
  rw [hbit] at he
  exact Multiplicative.toAdd.injective he.symm

#print axioms detects_at
end
end XG.Size
