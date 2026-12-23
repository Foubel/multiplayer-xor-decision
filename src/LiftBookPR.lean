import LiftBookData
import LiftBookGroupPR

/-! Primitive recursion for the finite obstruction check. Every list access
uses the same default as the executable test, even on malformed inputs. -/
namespace XG.LiftRun.Book
open Primrec

variable {A : Type} [Primcodable A]
variable {a : A → Raw} {b : A → RawGroup} {k t i : A → ℕ}
variable {u v : A → Vec} {l s r : A → Layer} {c : A → Chain}

private theorem lineP (hc : Primrec c) (hi : Primrec i) :
    Primrec fun z => line (c z) (i z) :=
  (list_getD []).comp hc hi

private theorem tagP (hu : Primrec u) (hi : Primrec i) :
    Primrec fun z => tag (u z) (i z) :=
  (list_getD 0).comp hu hi

private theorem memP : PrimrecRel (fun x (l : Layer) => x ∈ l) := by
  have h : PrimrecPred (fun z : Vec × Layer => ∃ y ∈ z.2, z.1 = y) :=
    Wire.PR.anyIn snd (Primrec.eq.comp (fst.comp fst) snd)
  exact h.of_eq (by simp)

private theorem constOneP (hb : Primrec b) (hk : Primrec k) :
    Primrec fun z => constOne (b z) (k z) :=
  list_map (list_range.comp hk) (unitP.comp (hb.comp fst)).to₂

private theorem quotP (hb : Primrec b) (hk : Primrec k) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun z => quot (b z) (k z) (u z) (v z) := by
  unfold quot products
  apply list_map (list_range.comp hk)
  exact (mulP (hb.comp fst) (tagP (hu.comp fst) snd)
    (invP (hb.comp fst) (tagP (hv.comp fst) snd))).to₂

private theorem bracketP {x y : A → ℕ} (hb : Primrec b) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun z => bracket (b z) (x z) (y z) :=
  mulP hb (mulP hb (mulP hb hx hy) (invP hb hx)) (invP hb hy)

private theorem cornersP (hb : Primrec b) (hk : Primrec k) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun z => corners (b z) (k z) (u z) (v z) := by
  unfold corners products
  apply list_map (list_range.comp hk)
  exact (bracketP (hb.comp fst) (tagP (hu.comp fst) snd) (tagP (hv.comp fst) snd)).to₂

private theorem isGroupP (hb : Primrec b) (hk : Primrec k) (hl : Primrec l) :
    PrimrecPred fun z => isGroup (b z) (k z) (l z) := by
  unfold isGroup
  refine .and (memP.comp (constOneP hb hk) hl) ?_
  apply Wire.PR.allIn hl
  apply Wire.PR.allIn (hl.comp fst)
  exact memP.comp (quotP (hb.comp (fst.comp fst)) (hk.comp (fst.comp fst))
    (snd.comp fst) snd) (hl.comp (fst.comp fst))

private theorem stepP (hb : Primrec b) (hk : Primrec k) (hs : Primrec s)
    (hl : Primrec l) (hr : Primrec r) :
    PrimrecPred fun z => step (b z) (k z) (s z) (l z) (r z) := by
  unfold step
  apply Wire.PR.allIn hl
  apply Wire.PR.allIn (hs.comp fst)
  exact memP.comp (cornersP (hb.comp (fst.comp fst)) (hk.comp (fst.comp fst))
    (snd.comp fst) snd) (hr.comp (fst.comp fst))

private theorem seriesP (hb : Primrec b) (hk : Primrec k) (ht : Primrec t) (hc : Primrec c) :
    PrimrecPred fun z => series (b z) (k z) (t z) (c z) := by
  unfold series
  refine .and ?_ ?_
  · apply Wire.PR.bounded ht
    exact isGroupP (hb.comp fst) (hk.comp fst) (lineP (hc.comp fst) snd)
  · apply Wire.PR.bounded (nat_sub.comp ht (const 1))
    exact stepP (hb.comp fst) (hk.comp fst) (lineP (hc.comp fst) (const 0))
      (lineP (hc.comp fst) snd) (lineP (hc.comp fst) (succ.comp snd))

private theorem atColumnP (ha : Primrec a) (hu : Primrec u) (hi : Primrec i) :
    Primrec fun z => atColumn (a z) (u z) (i z) := by
  unfold atColumn products
  apply list_map (list_range.comp (fst.comp ha))
  exact (tagP (hu.comp fst)
    (Wire.PR.askP (PR.dataP.comp (ha.comp fst)) snd (hi.comp fst))).to₂

private theorem valueP {w : A → Wire.Word} (hb : Primrec b) (hu : Primrec u) (hw : Primrec w) :
    Primrec fun z => value (b z) (u z) (w z) := by
  refine list_foldr (h := fun z (p : (ℕ × Bool) × ℕ) =>
    mul (b z) (bif p.1.2 then tag (u z) p.1.1 else inv (b z) (tag (u z) p.1.1)) p.2)
      hw (unitP.comp hb) ?_
  unfold Primrec₂
  have h := tagP (hu.comp (fst (β := (ℕ × Bool) × ℕ))) (fst.comp (fst.comp snd))
  exact mulP (hb.comp fst) (Primrec.cond (snd.comp (fst.comp snd)) h
    (invP (hb.comp fst) h)) (snd.comp snd)

private theorem atWordP (ha : Primrec a) (hb : Primrec b) (hu : Primrec u) :
    Primrec fun z => atWord (a z) (b z) (u z) := by
  unfold atWord products
  apply list_map (list_range.comp (fst.comp ha))
  exact (valueP (hb.comp fst) (hu.comp fst)
    (Wire.PR.readP (PR.dataP.comp (ha.comp fst)) (PR.sourceP.comp (ha.comp fst)) snd)).to₂

private theorem checksP (ha : Primrec a) (hb : Primrec b) (hu : Primrec u) (hc : Primrec c) :
    PrimrecPred fun z => Checks (a z) (b z) (u z) (c z) := by
  unfold Checks
  refine .and (lawsP.comp hb) (.and ?_
    (.and (seriesP hb (fst.comp ha) (PR.targetP.comp ha) hc) (.and ?_ ?_)))
  · apply Wire.PR.bounded (fst.comp (snd.comp (snd.comp ha)))
    exact nat_lt.comp (tagP (hu.comp fst) snd) (orderP.comp (hb.comp fst))
  · apply Wire.PR.bounded (fst.comp (snd.comp ha))
    exact memP.comp (atColumnP (ha.comp fst) (hu.comp fst) snd) (lineP (hc.comp fst) (const 0))
  · exact (memP.comp (atWordP ha hb hu)
      (lineP hc (nat_sub.comp (PR.targetP.comp ha) (const 1)))).not

theorem testP : PrimrecRel Test := by
  change PrimrecPred (fun z : Raw × Booklet => Checks z.1 z.2.1 z.2.2.1 z.2.2.2)
  exact checksP fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))

#print axioms testP
end XG.LiftRun.Book
