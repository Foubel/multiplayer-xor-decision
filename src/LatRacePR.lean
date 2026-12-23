import LatRace

/-! Primitive recursion for each finite stage, including the test of
a separating character via a cyclic game. -/
namespace XG.Lat.Query
open Cyclic.Code Primrec
open Wire (Word Vec)
variable {A : Type} [Primcodable A]

theorem okP : PrimrecPred OK := by
  apply PrimrecPred.and (PR.okP.comp fst)
  apply Wire.PR.allIn snd
  exact nat_lt.comp (fst.comp snd) (fst.comp (snd.comp (fst.comp fst)))

theorem amountP {l : A → Word} {e : A → ℕ} (hl : Primrec l) (he : Primrec e) (b : Bool) :
    Primrec (fun a => amountOf (l a) (e a) b) := by
  exact list_foldr (h := fun a (p : (ℕ × Bool) × ℕ) =>
    if p.1 = (e a,b) then p.2+1 else p.2) hl (const 0)
    (Primrec.ite (Primrec.eq.comp (fst.comp snd) ((he.comp fst).pair (const b)))
      (nat_add.comp (snd.comp snd) (const 1)) (snd.comp snd)).to₂

theorem equalP {m : A → ℕ} {u v : A → Word} (hm : Primrec m) (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred (fun a => Equal (m a) (u a) (v a)) := by
  unfold Equal
  apply Wire.PR.bounded hm
  exact Primrec.eq.comp
    (nat_add.comp (amountP (hu.comp fst) snd true) (amountP (hv.comp fst) snd false))
    (nat_add.comp (amountP (hv.comp fst) snd true) (amountP (hu.comp fst) snd false))

theorem acceptsP : PrimrecRel Accepts := by
  change PrimrecPred (fun z : Data × Word => Accepts z.1 z.2)
  unfold Accepts
  apply PrimrecPred.and
  · apply Wire.PR.allIn snd
    exact nat_lt.comp (fst.comp snd) (fst.comp (snd.comp (fst.comp (fst.comp fst))))
  · refine .and (equalP (fst.comp (snd.comp (fst.comp fst))) (snd.comp fst) snd) ?_
    apply Wire.PR.bounded (fst.comp (fst.comp fst))
    exact Primrec.eq.comp (Wire.PR.reduceP.comp (Wire.PR.readP
      (PR.baseP.comp (fst.comp (fst.comp fst))) (snd.comp fst) snd)) (const [])

theorem wordAtP : Primrec₂ wordAt := by
  unfold Primrec₂
  simp only [wordAt_eq]
  exact Size.Enum.findP (Size.Enum.rowsP.comp (Check.alphabetP.comp (fst.comp fst)) snd)
    (acceptsP.decide.comp (fst.comp fst) snd).to₂

theorem retargetP {a : A → Raw} {r : A → ℕ} {v : A → Vec}
    (ha : Primrec a) (hr : Primrec r) (hv : Primrec v) :
    Primrec fun i => retarget (a i) (r i) (v i) := by
  unfold retarget
  exact (fst.comp ha).pair ((fst.comp (snd.comp ha)).pair
    ((fst.comp (snd.comp (snd.comp ha))).pair (hr.pair
      ((fst.comp (snd.comp (snd.comp (snd.comp (snd.comp ha))))).pair hv))))

theorem givesP {a : A → Data} {r : A → ℕ} {v : A → Vec}
    (ha : Primrec a) (hr : Primrec r) (hv : Primrec v) :
    Primrec fun i => gives (a i) (r i) (v i) := by
  have hb := retargetP (fst.comp ha) hr hv
  have hp := nat_mod.comp (PR.totalP.comp hb (snd.comp ha)) hr
  refine Primrec.and.comp ?_ (raw_primrec.comp hb)
  refine (Primrec.not.comp (Primrec.eq.comp hp (const 0)).decide).of_eq ?_
  intro i
  apply Bool.eq_iff_iff.mpr
  simp [bne_iff_ne]

theorem separatorP : Primrec₂ separator := by
  unfold Primrec₂ separator
  exact Size.Enum.findP (Wire.PR.tuplesP.comp snd (fst.comp (snd.comp (fst.comp fst))))
    (givesP (fst.comp fst) (snd.comp fst) snd).to₂

theorem stopP : PrimrecRel Stop :=
  .or (Primrec.eq.comp (option_isSome.comp (wordAtP.comp fst snd)) (const true))
      (Primrec.eq.comp (option_isSome.comp (separatorP.comp fst (nat_add.comp snd (const 2)))) (const true))

#print axioms stopP
end XG.Lat.Query
