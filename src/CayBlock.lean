import CayAverage
import CayReflect

/-! Coset words for any cyclic quotient with an odd-order kernel. -/
namespace XG.Cayley
noncomputable section
open scoped Classical
variable {G P : Type} [Group G] [Group P] {n : ℕ} (π : G →* P)

def copy (r : G) : FreeGroup π.ker →* FreeGroup G :=
  FreeGroup.map (fun x : π.ker => (x:G)*r)

def block (e : Bool) (r : G) : FreeGroup π.ker →* FreeGroup (Bool × G) :=
  FreeGroup.map (fun x : π.ker => (e,(x:G)*r))

theorem read_false (a r : G) (w : FreeGroup π.ker) :
    FreeGroup.map (questions a) (block π false r w) = copy π r w := by
  simp only [block,copy,FreeGroup.map.comp,Function.comp_def,questions,Bool.false_eq_true,↓reduceIte]

theorem read_true (a r : G) (w : FreeGroup π.ker) :
    FreeGroup.map (questions a) (block π true r w) = copy π (r*a) w := by
  simp only [block,copy,FreeGroup.map.comp,Function.comp_def,questions,↓reduceIte,mul_assoc]

theorem copy_eq {w : FreeGroup π.ker} (hi : Invariant n w) {r s : G} (h : π r = π s) :
    quo _ n (copy π r w) = quo _ n (copy π s w) := by
  let c : π.ker := ⟨r/s, by rw [MonoidHom.mem_ker,map_div,div_eq_one,h]⟩
  have he : copy π s (tr c w) = copy π r w := by
    simp only [copy,tr,FreeGroup.map.comp,Function.comp_def,Subgroup.coe_mul,mul_assoc]
    simp only [c,div_mul_cancel]
  rw [← he]
  exact quo_respects _ (hi c)

theorem score_false [Fintype π.ker] {w : FreeGroup π.ker} (ho : OddCounts w) (r : G) :
    sign (block π false r w) = 1 := by
  apply Multiplicative.toAdd.injective
  change ((sign.comp (block π false r)) w).toAdd = 0
  rw [ho]
  simp [block,target]

theorem score_true_one [Fintype π.ker] {w : FreeGroup π.ker} (ho : OddCounts w) :
    (sign (block π true 1 w)).toAdd = 1 := by
  change ((sign.comp (block π true 1)) w).toAdd = _
  rw [ho,Finset.sum_eq_single (1 : π.ker)]
  · simp [block,target]
  · intro b _ hb
    have hh : (b : G) ≠ 1 := fun e => hb (Subtype.ext e)
    simp [block,target,hh]
  · simp

theorem score_true_other [Fintype π.ker] {w : FreeGroup π.ker} (ho : OddCounts w)
    {r : G} (hr : π r ≠ 1) : sign (block π true r w) = 1 := by
  apply Multiplicative.toAdd.injective
  change ((sign.comp (block π true r)) w).toAdd = 0
  rw [ho]
  apply Finset.sum_eq_zero
  intro b _
  have hh : (b:G)*r ≠ 1 := by
    intro he
    have hb : π (b:G) = 1 := b.property
    apply hr
    simpa [map_mul,hb] using congrArg π he
  simp [block,target,hh]

def series (w : FreeGroup π.ker) (b : G) :=
  ((List.range (orderOf (π b))).map fun i =>
    block π false (b^i) w * (block π true (b^i)⁻¹ w)⁻¹).prod

theorem series_deep {w : FreeGroup π.ker} (hi : Invariant n w) {b : G}
    (a : G) (hc : ∃ t < orderOf (π b), (π b)^t = π a) :
    FreeGroup.map (questions a) (series π w b) ∈ delta (FreeGroup G) n := by
  obtain ⟨t,ht,he⟩ := hc
  rw [← quo_one,series]
  simp only [map_list_prod,List.map_map,Function.comp_def,map_mul,map_inv,
      read_false,read_true]
  apply cycle_cancel (fun i => quo _ n (copy π (b^i) w))
    (fun i => quo _ n (copy π ((b^i)⁻¹*a) w)) _ t ht
  intro i j hh
  apply copy_eq π hi
  rw [map_mul,map_inv,map_pow,map_pow,← he,inv_mul_eq_iff_eq_mul,← pow_add]
  rcases hh with hh | hh
  · rw [hh]
  · rw [hh,pow_add,pow_orderOf_eq_one,mul_one]

theorem series_odd [Finite P] [Fintype π.ker] {w : FreeGroup π.ker}
    (ho : OddCounts w) (b : G) :
    sign (series π w b) ≠ 1 := by
  have hb : 0 < orderOf (π b) := orderOf_pos _
  rw [series,map_list_prod,List.map_map,← List.prod_toFinset _ List.nodup_range,
      List.toFinset_range,Finset.prod_eq_single 0]
  · simp only [Function.comp_apply,map_mul,map_inv,score_false π ho,pow_zero,inv_one,one_mul]
    intro he
    have hh : sign (block π true 1 w) = 1 := inv_eq_one.mp he
    have hn := score_true_one π ho
    rw [hh,toAdd_one] at hn
    exact zero_ne_one hn
  · intro i hi hne
    have hn : π (b^i)⁻¹ ≠ 1 := by
      rw [map_inv,map_pow,Ne,inv_eq_one]
      intro h
      exact (not_le_of_gt (Finset.mem_range.mp hi))
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (orderOf_dvd_iff_pow_eq_one.mpr h))
    simp only [Function.comp_apply,map_mul,map_inv,score_false π ho,score_true_other π ho hn,
      inv_one,one_mul]
  · simp [hb]

end
end XG.Cayley
