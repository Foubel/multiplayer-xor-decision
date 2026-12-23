import CycWirePositive
import WirePrimPositive

/-! Primitive recursion for the positive verifier, with the modulus
read from the instance in the period and colour tests. -/
namespace XG.Cyclic.Code.PR
open Wire (Vec Moves)
open Primrec
variable {A : Type} [Primcodable A]

theorem turnsP {s : A → Moves} {i x b u : A → ℕ} (hs : Primrec s)
    (hi : Primrec i) (hx : Primrec x) (hb : Primrec b) (hu : Primrec u) :
    Primrec fun a => turns (s a) (i a) (x a) (b a) (u a) := by
  have hh : Primrec₂ (fun a j => turns (s a) (i a) (x a) (b a) j) :=
    nat_rec (g := fun a (z : ℕ × ℕ) => Wire.sw (s a) (i a) (x a) z.2)
      hb (Wire.PR.swP (hs.comp fst) (hi.comp fst) (hx.comp fst) (snd.comp snd)).to₂
  exact hh.comp Primrec.id hu

theorem valueP {c : A → Paint} {v : A → Vec} (hc : Primrec c) (hv : Primrec v) :
    Primrec fun a => value (c a) (v a) := by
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

theorem inkP {u : A → Raw} {c : A → Paint} {v : A → Vec}
    (hu : Primrec u) (hc : Primrec c) (hv : Primrec v) :
    Primrec fun a => ink (u a) (c a) (v a) :=
  option_map (valueP hc hv) (nat_mod.comp snd (modulusP.comp (hu.comp fst))).to₂

theorem movesP {u : A → Raw} {d : A → ℕ} {s : A → Moves}
    (hu : Primrec u) (hd : Primrec d) (hs : Primrec s) :
    PrimrecPred fun a => MovesOK (u a) (d a) (s a) := by
  unfold MovesOK
  apply Wire.PR.bounded (fst.comp hu)
  apply Wire.PR.bounded (fst.comp (snd.comp (snd.comp (hu.comp fst))))
  apply Wire.PR.bounded (hd.comp (fst.comp fst))
  have hs' := hs.comp (fst.comp (fst.comp fst)) (α := ((A × ℕ) × ℕ) × ℕ)
  have f := Wire.PR.swP hs' (snd.comp (fst.comp fst)) (snd.comp fst) snd
  exact .and (nat_lt.comp f (hd.comp (fst.comp (fst.comp fst))))
    (Primrec.eq.comp (turnsP hs' (snd.comp (fst.comp fst)) (snd.comp fst) snd
      (modulusP.comp (hu.comp (fst.comp (fst.comp fst))))) snd)

theorem paintP {u : A → Raw} {d : A → ℕ} {s : A → Moves} {c : A → Paint}
    (hu : Primrec u) (hd : Primrec d) (hs : Primrec s) (hc : Primrec c) :
    PrimrecPred fun a => Painted (u a) (d a) (s a) (c a) := by
  unfold Painted
  apply PrimrecPred.and
  · apply Wire.PR.anyIn (Wire.PR.tuplesP.comp hd (fst.comp hu))
    exact (Primrec.eq.comp (inkP (hu.comp fst) (hc.comp fst) snd) (const none)).not
  · apply Wire.PR.bounded (fst.comp (snd.comp hu))
    apply Wire.PR.allIn (Wire.PR.tuplesP.comp (hd.comp fst) (fst.comp (hu.comp fst)))
    apply Primrec.eq.comp
    · exact inkP (hu.comp (fst.comp fst)) (hc.comp (fst.comp fst))
        (Wire.PR.updateP (baseP.comp (hu.comp (fst.comp fst)))
          (hs.comp (fst.comp fst)) (snd.comp fst) snd)
    · apply option_map (inkP (hu.comp (fst.comp fst)) (hc.comp (fst.comp fst)) snd)
      have h := hu.comp (fst.comp (fst.comp fst)) (α := ((A × ℕ) × Vec) × ℕ)
      exact (nat_mod.comp (nat_add.comp (labelP.comp h (snd.comp (fst.comp fst))) snd)
        (modulusP.comp h)).to₂

theorem positiveP : PrimrecRel Positive := by
  change PrimrecPred (fun z : Raw × Model => Positive z.1 z.2)
  exact .and (nat_lt.comp (const 0) (fst.comp snd))
    (.and (movesP fst (fst.comp snd) (fst.comp (snd.comp snd)))
          (paintP fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))

#print axioms positiveP

end XG.Cyclic.Code.PR
