import LiftBookDef

/-! Primitive-recursive access to finite group tables. The three checks
on indices are bounded by the order stored in the input. -/
namespace XG.LiftRun.Book
open Primrec

theorem orderP : Primrec order := fst
theorem unitP : Primrec unit := fst.comp snd

variable {A : Type} [Primcodable A] {b : A → RawGroup} {x y : A → ℕ}

theorem invP (hb : Primrec b) (hx : Primrec x) :
    Primrec fun a => inv (b a) (x a) :=
  (list_getD 0).comp (fst.comp (snd.comp (snd.comp hb))) hx

theorem mulP (hb : Primrec b) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => mul (b a) (x a) (y a) :=
  (list_getD 0).comp ((list_getD []).comp (snd.comp (snd.comp (snd.comp hb))) hx) hy

theorem lawsP : PrimrecPred Laws := by
  unfold Laws
  refine .and (nat_lt.comp unitP orderP) ?_
  apply Wire.PR.bounded orderP
  refine .and (nat_lt.comp (invP fst snd) (orderP.comp fst)) ?_
  refine .and (Primrec.eq.comp (mulP fst (unitP.comp fst) snd) snd) ?_
  refine .and (Primrec.eq.comp (mulP fst snd (unitP.comp fst)) snd) ?_
  refine .and (Primrec.eq.comp (mulP fst (invP fst snd) snd) (unitP.comp fst)) ?_
  apply Wire.PR.bounded (orderP.comp fst)
  refine .and (nat_lt.comp (mulP (fst.comp fst) (snd.comp fst) snd)
    (orderP.comp (fst.comp fst))) ?_
  apply Wire.PR.bounded (orderP.comp (fst.comp fst))
  have groupP := fst.comp (fst.comp fst) (α := ((RawGroup × ℕ) × ℕ) × ℕ)
  exact Primrec.eq.comp
    (mulP groupP (mulP groupP (snd.comp (fst.comp fst)) (snd.comp fst)) snd)
    (mulP groupP (snd.comp (fst.comp fst)) (mulP groupP (snd.comp fst) snd))

#print axioms lawsP
end XG.LiftRun.Book
