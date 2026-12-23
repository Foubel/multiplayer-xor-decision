import WirePrimBase

namespace XG.Wire.PR
open Primrec
abbrev Letter := ℕ × Bool

def cancel (u : Letter) (w : Word) : Word :=
  List.casesOn w [u] fun v l =>
    if u.1 = v.1 ∧ u.2 = !v.2 then l else u :: v :: l

theorem cancelP : Primrec₂ cancel := by
  change Primrec (fun a : Letter × Word => cancel a.1 a.2)
  unfold cancel
  refine list_casesOn (h := fun (a v : Letter × Word) => if a.1.1 = v.1.1 ∧ a.1.2 = !v.1.2 then
      v.2 else a.1 :: v.1 :: v.2) snd (list_cons.comp fst (const [])) ?_
  unfold Primrec₂
  apply Primrec.ite
  · exact .and (Primrec.eq.comp (fst.comp (fst.comp fst)) (fst.comp (fst.comp snd)))
       (Primrec.eq.comp (snd.comp (fst.comp fst)) (Primrec.not.comp (snd.comp (fst.comp snd))))
  · exact snd.comp snd
  · exact list_cons.comp (fst.comp fst) (list_cons.comp (fst.comp snd) (snd.comp snd))

theorem reduceP : Primrec (fun w : Word => FreeGroup.reduce w) :=
  list_rec (h := fun (_ : Word) (v : Letter × Word × Word) => cancel v.1 v.2.2)
    Primrec.id (const ([] : Word)) (cancelP.comp (fst.comp snd) (snd.comp (snd.comp snd))).to₂

theorem negativeP : PrimrecRel Negative := by
  change PrimrecPred (fun z : Raw × Word => Negative z.1 z.2)
  unfold Negative
  apply PrimrecPred.and
  · apply allIn snd
    exact nat_lt.comp (fst.comp snd) (fst.comp (snd.comp (fst.comp fst)))
  · apply PrimrecPred.and
    · exact Primrec.eq.comp (parityP fst snd) (const true)
    · apply bounded (fst.comp fst)
      exact Primrec.eq.comp (reduceP.comp (readP (fst.comp fst) (snd.comp fst) snd)) (const [])

end XG.Wire.PR
