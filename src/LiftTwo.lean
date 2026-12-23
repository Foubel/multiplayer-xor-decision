import LatDecision
import LiftRun

/-! At depth two the unpromised problem is precisely membership of
the exponent lattice, so a separate small-certificate search applies. -/
namespace XG.LiftRun
open FinDet Lat.Query
variable {k m n : ℕ}

theorem diff_first (w : FreeGroup (Fin m)) :
    deep 2 w ↔ exponents _ w = 1 := by
  refine ⟨fun h => delta2_zero _ ((delta_deep (by decide : 0 < 2)).mpr h),?_⟩
  let row : Table 1 m m := fun _ e => e
  have v (x : FreeGroup (Fin m)) : x ∈ FinDet.stage row 1 :=
    (mem_stage row 1).mpr fun _ => Aug.diff_mem_fil _
  have E (x : FreeGroup (Fin m)) : lead row 1 x =
      ∑ e, (exponents _ x).toAdd e • lead row 1 (FreeGroup.of e) := by
    induction x using FreeGroup.induction_on with
    | one => simp
    | of e => simp [exponents,ite_smul]
    | inv_of e ih => simp only [map_inv,toAdd_inv,Pi.neg_apply,neg_smul,
        Finset.sum_neg_distrib,lead_neg row 1 (v _),ih]
    | mul x y hx hy =>
      simp only [lead_mul row 1 (v x),map_mul,toAdd_mul,Pi.add_apply,add_smul,
        Finset.sum_add_distrib,hx,hy]
  intro hw
  have e : lead row 1 w = 0 := by simp [E w,hw]
  have h := (mem_stage row _).mp ((lead_ker row _ w).mp e) 0
  have he : FreeGroup.map (row 0) w = w := by simp [row]
  rw [he] at h
  exact h

theorem two_iff (q : Table k m n) (w : Letters m) :
    (∃ v, Solves q 2 w v) ↔ vector w ∈ lattice (exactWord q) := by
  constructor
  · rintro ⟨v,hv,he⟩
    refine ⟨FreeGroup.mk w*(FreeGroup.mk v)⁻¹,fun i => ?_,?_⟩
    · rw [map_mul,map_inv,he,mul_inv_cancel]
    · rw [map_mul,map_inv,(diff_first _).mp hv,inv_one,mul_one]
      rfl
  · rintro ⟨z,hz,he⟩
    have H : exponents _ z = exponents _ (FreeGroup.mk w) :=
      congrArg Multiplicative.ofAdd he
    refine ⟨(FreeGroup.mk w*z⁻¹).toWord,?_⟩
    rw [Solves,FreeGroup.mk_toWord,diff_first,map_mul,map_inv,H,mul_inv_cancel]
    refine ⟨rfl,fun i => ?_⟩
    rw [map_mul,map_inv,hz i,inv_one,mul_one]

theorem two_criterion (q : Table k m n) (w : Letters m) :
    (query (input q w)).1.isSome = true ↔ ∃ v, Solves q 2 w v :=
  (characterization q w).1.trans (two_iff q w).symm

#print axioms two_criterion
end XG.LiftRun
