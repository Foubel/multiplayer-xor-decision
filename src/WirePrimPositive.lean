import WirePrimBase

namespace XG.Wire.PR
open Primrec
variable {A : Type} [Primcodable A]

theorem tuplesP : Primrec₂ tuples := by
  refine nat_rec (g := fun d (u : ℕ × List Vec) =>
    (List.range d).flatMap (fun x => u.2.map (fun v => x::v))) (const [[]]) ?_
  unfold Primrec₂
  apply list_flatMap (list_range.comp fst)
  unfold Primrec₂
  apply list_map (snd.comp (snd.comp fst))
  exact (list_cons.comp (snd.comp fst) snd).to₂

theorem inkP {c : A → Paint} {v : A → Vec} (hc : Primrec c) (hv : Primrec v) :
    Primrec fun a => ink (c a) (v a) := by
  apply option_getD.comp _ (const none)
  refine (listLookup.comp hv hc).of_eq ?_
  intro a
  generalize c a = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨x,b⟩
    have h : @BEq.beq Vec instBEqOfDecidableEq (v a) x = (v a == x) := by
      apply Bool.eq_iff_iff.mpr
      simp
    simp only [List.lookup,h,ih]

theorem swP {s : A → Moves} {i x b : A → ℕ} (hs : Primrec s) (hi : Primrec i)
    (hx : Primrec x) (hb : Primrec b) : Primrec fun a => sw (s a) (i a) (x a) (b a) :=
  (list_getD 0).comp ((list_getD []).comp ((list_getD []).comp hs hi) hx) hb

theorem updateP {r : A → Raw} {s : A → Moves} {e : A → ℕ} {v : A → Vec}
    (hr : Primrec r) (hs : Primrec s) (he : Primrec e) (hv : Primrec v) :
    Primrec fun a => update (r a) (s a) (e a) (v a) := by
  unfold update
  apply list_map (list_range.comp (fst.comp hr))
  exact (swP (hs.comp fst) snd (askP (hr.comp fst) snd (he.comp fst))
    ((list_getD 0).comp (hv.comp fst) snd)).to₂

theorem movesP {r : A → Raw} {d : A → ℕ} {s : A → Moves}
    (hr : Primrec r) (hd : Primrec d) (hs : Primrec s) :
    PrimrecPred fun a => MovesOK (r a) (d a) (s a) := by
  unfold MovesOK
  apply bounded (fst.comp hr)
  apply bounded (fst.comp (snd.comp (snd.comp (hr.comp fst))))
  apply bounded (hd.comp (fst.comp fst))
  have hs' := hs.comp (fst.comp (fst.comp fst)) (α := ((A × ℕ) × ℕ) × ℕ)
  have f := swP hs' (snd.comp (fst.comp fst)) (snd.comp fst) snd
  exact .and (nat_lt.comp f (hd.comp (fst.comp (fst.comp fst))))
    (Primrec.eq.comp (swP hs' (snd.comp (fst.comp fst)) (snd.comp fst) f) snd)

theorem paintP {r : A → Raw} {d : A → ℕ} {s : A → Moves} {c : A → Paint}
    (hr : Primrec r) (hd : Primrec d) (hs : Primrec s) (hc : Primrec c) :
    PrimrecPred fun a => Painted (r a) (d a) (s a) (c a) := by
  unfold Painted
  apply PrimrecPred.and
  · apply anyIn (tuplesP.comp hd (fst.comp hr))
    exact (Primrec.eq.comp (inkP (hc.comp fst) snd) (const none)).not
  · apply bounded (fst.comp (snd.comp hr))
    apply allIn (tuplesP.comp (hd.comp fst) (fst.comp (hr.comp fst)))
    apply Primrec.eq.comp
    · exact inkP (hc.comp (fst.comp fst))
        (updateP (hr.comp (fst.comp fst)) (hs.comp (fst.comp fst)) (snd.comp fst) snd)
    · apply option_map (inkP (hc.comp (fst.comp fst)) snd)
      exact (xorP.comp (signP (hr.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))) snd).to₂

theorem positiveP : PrimrecRel Positive := by
  change PrimrecPred (fun z : Raw × Model => Positive z.1 z.2)
  exact .and (nat_lt.comp (const 0) (fst.comp snd))
    (.and (movesP fst (fst.comp snd) (fst.comp (snd.comp snd)))
          (paintP fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))

end XG.Wire.PR
