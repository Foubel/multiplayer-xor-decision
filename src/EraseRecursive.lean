import EraseSpec

/-! The expansion at the origin and the exact-length search are primitive
recursive. The decision uses the total solver for the expanded table. -/
namespace XG.Marked
open XG.LiftRun Primrec
open Wire (Word)

theorem rawWrapP : Primrec rawWrap := by
  unfold rawWrap
  apply list_flatMap Primrec.id
  unfold Primrec₂
  exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true))
    (list_cons.comp ((succ.comp (fst.comp snd)).pair (const true)) (const [(0,false)]))
    (list_cons.comp (const (0,true))
      (list_cons.comp ((succ.comp (fst.comp snd)).pair (const false)) (const [])))

theorem growRawP : Primrec growRaw := by
  unfold growRaw
  exact fst.pair ((succ.comp (fst.comp snd)).pair ((fst.comp (snd.comp snd)).pair
    (PR.targetP.pair ((list_map (fst.comp (snd.comp (snd.comp (snd.comp snd))))
      (list_cons.comp (const 0) snd).to₂).pair (rawWrapP.comp PR.sourceP)))))

theorem validP : PrimrecPred Valid :=
  .and (nat_lt.comp (const 0) (fst.comp (snd.comp snd))) PR.okP

theorem matchesP : PrimrecRel Matches := by
  change PrimrecPred (fun z : Raw × Word => Matches z.1 z.2)
  exact .and (PR.legalP.comp fst snd)
    (PR.goodP.comp (growRawP.comp fst) (rawWrapP.comp snd))

theorem stageP : Primrec₂ stage := by
  unfold Primrec₂
  simp only [stage_eq]
  exact Size.Enum.findP
    (Size.Enum.rowsP.comp (PR.alphabetP.comp (fst.comp (snd.comp fst))) snd)
    (matchesP.decide.comp (fst.comp fst) snd).to₂

theorem checkC : Computable check := by
  refine (Computable.cond validP.decide.to_comp
    (option_isSome.to_comp.comp (solveAnyC.comp growRawP.to_comp)) (.const false)).of_eq ?_
  intro a
  by_cases h : Valid a <;> simp [check_solve,h]

#print axioms stageP
#print axioms checkC
end XG.Marked
