import LiftRunSolve

/-! Exact scope of the promise in low arities and on short words. -/
namespace XG.LiftRun
open Wire (erase)
variable {k m n : ℕ}

theorem deep_short {d : ℕ} {w : Letters m} (hl : w.length < d)
    (hd : deep d (FreeGroup.mk w)) : FreeGroup.mk w = 1 := by
  have hd' := (depth_erase (by omega : 0 < d) w).mpr hd
  have hs : (FreeGroup.reduce (w.map erase)).length < d :=
    Nat.lt_of_le_of_lt FreeGroup.reduce.red.length_le (by simpa using hl)
  have he := (depth_short hs).mp hd'
  apply FreeGroup.map_injective Fin.val_injective
  rw [map_one]
  change FreeGroup.mk (w.map erase) = 1
  rw [← FreeGroup.toWord_mk] at he
  exact FreeGroup.mk_toWord.symm.trans (congrArg FreeGroup.mk he)

variable (q : Table k m n) (t : ℕ) (w : Letters m)

theorem deepWord_short (hl : w.length < t) :
    deepWord q t (FreeGroup.mk w) ↔ exactWord q (FreeGroup.mk w) := by
  refine ⟨?_,exact_deep q t⟩
  intro h i
  specialize h i
  rw [FreeGroup.map.mk] at h ⊢
  exact deep_short (by simpa using hl) h

theorem same_readings_deep (ht : 0 < t) {v : Letters m} (h : Solves q t w v) :
    deepWord q t (FreeGroup.mk w) := by
  intro i
  rw [← h.2 i,← delta_deep ht]
  exact delta_map _ ((delta_deep ht).mpr h.1)

theorem checked_small (hk : k ≤ 2) (ht : 2 ≤ t) :
    (checked q t w).isSome = true ↔ ∃ v, Solves q t w v := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v,(checked_spec q t w hv).1⟩
  · rintro ⟨v,hv⟩
    rw [checked_isSome,Grid.bound,Nat.sub_eq_zero_of_le hk,Grid.runCost]
    exact ⟨ht,same_readings_deep q t w (by omega) hv⟩

theorem run_empty_iff (ht : 2 ≤ t) (hw : deepWord q (Grid.bound k t) (FreeGroup.mk w)) :
    run q t w ht hw = [] ↔ exactWord q (FreeGroup.mk w) := by
  obtain ⟨hs,hm⟩ := run_spec q t w ht hw
  constructor
  · intro e i
    have hi := (hs.2 i).symm
    rwa [e,← FreeGroup.one_eq_mk,map_one] at hi
  · intro h
    have he : Solves q t w [] := by
      rw [Solves,← FreeGroup.one_eq_mk,← delta_deep (by omega : 0 < t)]
      exact ⟨Subgroup.one_mem _,fun i => (map_one _).trans (h i).symm⟩
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hm [] he))

theorem checked_short (ht : 2 ≤ t) (hl : w.length < Grid.bound k t) :
    checked q t w = some [] ↔ exactWord q (FreeGroup.mk w) := by
  constructor
  · intro h
    exact (deepWord_short q _ w hl).mp
      ((checked_isSome q t w).mp (Option.isSome_iff_exists.mpr ⟨[],h⟩)).2
  · intro h
    have hw := exact_deep q (Grid.bound k t) h
    have hp := (test_spec q t w ht).mpr hw
    rw [checked,dite_eq_left ht,dite_eq_left hp,(run_empty_iff q t w ht hw).mpr h]

theorem bound_three : Grid.bound 3 2 = 8 := by
  change Grid.phaseCost 3 3 2 = 8
  rw [← Grid.Costs.phase_eq]
  decide

theorem bound_gt_four (hk : 3 ≤ k) : 4 < Grid.bound k 2 := by
  by_cases h : k = 3
  · subst k
    rw [bound_three]
    decide
  by_cases h' : k = 4
  · subst k
    have e : Cut.bound 5 4 2 = 5 := by decide
    rw [Cut.bound_eq] at e
    omega
  have pos (n : ℕ) : 0 < coneSlope n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih =>
      rw [coneSlope]
      exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos n) ih) ih
  rw [Grid.bound,show k-2 = k-3+1 by omega,Grid.runCost]
  apply lt_of_lt_of_le _ (Grid.run_ge _ _ _)
  apply lt_of_lt_of_le _ (Grid.fold_ge _ _)
  rw [coneQ_affine,ite_eq_right (by omega),show 2-1=1 by rfl,Nat.mul_one]
  have hx := Nat.le_mul_of_pos_right (k-3+3-2+1) (pos (k-3+3-2))
  omega

/-- Above two rows the sufficient promise can fail even on a word
which already solves the lifting problem. -/
theorem checked_not_necessary (hk : 3 ≤ k) :
    ∃ (q : Table k 2 2) (w : Letters 2), Solves q 2 w w ∧ checked q 2 w = none := by
  let q : Table k 2 2 := fun _ e => e
  let w : Letters 2 := [(0,true),(1,true),(0,false),(1,false)]
  refine ⟨q,w,⟨(depth_erase (by decide : 0 < 2) w).mp (by decide),fun _ => rfl⟩,?_⟩
  have ne : ¬ exactWord q (FreeGroup.mk w) := by
    intro he
    have hr := he ⟨0,by omega⟩
    rw [FreeGroup.map.mk,FreeGroup.one_eq_mk] at hr
    have hu := FreeGroup.reduce.sound hr
    exact (by decide : FreeGroup.reduce w ≠ []) hu
  have hl : w.length < Grid.bound k 2 := bound_gt_four hk
  have hn := mt (deepWord_short q _ w hl).mp ne
  have ht := mt (test_spec q 2 w le_rfl).mp hn
  rw [checked,dite_eq_left le_rfl,dite_eq_right ht]

#print axioms checked_not_necessary
#print axioms checked_small
#print axioms checked_short
end XG.LiftRun
