import CycBlockDiag

/-! The auxiliary slot is assigned to outcome zero. All other slots
are assigned to their own outcome. These are orthogonal projections
commuting with every diagonal operator. -/
namespace XG.Cyclic.Block
noncomputable section

variable {I : Type} [DecidableEq I] [Zero I] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def select (a : I) : Space I V →L[ℂ] Space I V :=
  fromRows fun i => if i.getD 0 = a then coord i else 0

@[simp] theorem select_apply (a : I) (x : Space I V) (i : Option I) :
    select a x i = if i.getD 0 = a then x i else 0 := by
  rw [select,fromRows_apply]
  split <;> rfl

variable [Fintype I]

theorem select_pvm : Projections (select (I := I) (V := V)) where
  adj a x y := by
    rw [PiLp.inner_apply,PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [select_apply,select_apply]
    split <;> simp
  pair a b := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
    by_cases h : a = b
    · subst b
      simp only [ite_true,mul_apply_eq_comp,select_apply]
      split <;> rfl
    · by_cases hi : i.getD 0 = a
      · simp [hi,h]
      · simp [hi,h]
  unit := by
    refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
    rw [sum_apply,sum_coord]
    simp

theorem select_commute (a : I) (A : V →L[ℂ] V) : Commute (select a) (diag I A) := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  simp only [mul_apply_eq_comp,select_apply,diag_apply]
  split <;> simp

end
end XG.Cyclic.Block
