import CycLift
import CostFit
import CostTest

/-! The integer Gram criterion with any cyclic output group. -/
namespace XG.Cyclic
noncomputable section
open RatPoly RightDiff XG.Aug

variable {k m n r s : ℕ}

theorem score_rpos (t : Targets m r) (l : List (Fin m)) :
    (score t (rpos l)).toAdd = (l.map t).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [rpos_cons, map_mul, toAdd_mul, ih, add_comm, List.map_cons, List.sum_cons]
    simp [score]

theorem score_van (t : Targets m r) : Van 2 (fun w => (score t w).toAdd) := by
  rw [Van]
  intro x
  rw [Van]
  intro y
  rw [Van]
  funext g
  simp [D,add_sub_cancel_left]

theorem valid_of_test (q : Table k m n) (t : Targets m r) (h : Test q t s) :
    Valid q t := by
  intro w hw
  obtain ⟨x,hx⟩ := word_interpolate k s w
  have hfit : Fits q s x := by
    intro u
    have H := hx (featurePoly q u) (weaken (featurePoly_van q u))
    have equal : featurePoly q u w = featurePoly q u 1 := by
      unfold exactWord at hw
      simp only [featurePoly,hw,map_one]
    rw [equal,sub_self] at H
    simpa only [featurePoly_pos,zsmul_eq_mul,Int.cast_id] using H
  have hbit := h x ((gram_iff q s x).mpr hfit)
  have he := hx (fun g => (score t g).toAdd) (van_of_le (score_van t)
    (by unfold colDepth; omega))
  simp only [score_rpos, zsmul_eq_mul, map_one, toAdd_one, sub_zero] at he
  unfold labels at hbit
  rw [hbit] at he
  exact Multiplicative.toAdd.injective he.symm

theorem test_of_truncated (q : Table k m n) (t : Targets m r) (h : Truncated q t (s+1)) :
    Test q t s := by
  intro x hx
  obtain ⟨P,hP,hval⟩ := lift_sign q t s h
  have he := Expansion.eval_full q x ((gram_iff q s x).mp hx) P hP
  choose z hz ht using fun j => hval (rpos ((cols k m s).get j))
  simp_rw [hz] at he
  have hi : ∑ j, x j * z j = 0 := by exact_mod_cast he
  have hm := congrArg (Int.cast : ℤ → ZMod r) hi
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, ht, score_rpos] at hm
  exact hm

variable (q : Table k m n) (t : Targets m r)

theorem score_counts (w : FreeGroup (Fin m)) :
    (score t w).toAdd = ∑ i, (exponents _ w).toAdd i • t i := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of e =>
    simp [score, exponents, ite_smul]
  | inv_of e ih => simp only [map_inv, toAdd_inv, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, ih]
  | mul x y hx hy =>
    simp only [map_mul, toAdd_mul, Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]

theorem truncated_iff_lattice (s : ℕ) : Truncated q t s ↔ LatticeTest q t s := by
  constructor
  · rintro h z ⟨w, hw, rfl⟩
    rw [← score_counts, h w hw]
    rfl
  · intro h w hw
    have e := h _ ⟨w, hw, rfl⟩
    rw [← score_counts] at e
    exact congrArg Multiplicative.ofAdd e

theorem valid_lattice : Valid q t ↔ LatticeTest q t (Grid.bound k 2) :=
  (truncated_iff q t (lifting.2 q 2 le_rfl)).symm.trans (truncated_iff_lattice q t _)

theorem valid_test : Valid q t ↔ Test q t (degree k) := by
  refine ⟨fun h => test_of_truncated q t ?_, valid_of_test q t⟩
  rw [degree_eq]
  exact (truncated_iff q t (lifting.2 q 2 le_rfl)).mpr h

#print axioms valid_lattice
#print axioms valid_test
end
end XG.Cyclic
