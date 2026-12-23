import SizeSearchLists

/-!
Test one exact dimension. The two tables are enumerated separately,
so that an invalid move table never requires checking any paintings.
-/

namespace XG.Size
open Wire

/-- Turn raw move data into a typed switch, with precisely the dimension
stored in the returned model. -/
def switches (r : Raw) (w : Model) (hw : Positive r w) :
    Switch r.1 r.2.2.1 w.1 :=
  fun i x a => ⟨sw w.2.1 i x a, (hw.2.1 _ i.isLt _ x.isLt _ a.isLt).1⟩

theorem switches_invol (r : Raw) (w : Model) (hw : Positive r w) :
    Invol (switches r w hw) :=
  fun i x a => Fin.ext (hw.2.1 _ i.isLt _ x.isLt _ a.isLt).2

theorem ink_marked (r : Raw) (h : OK r) (w : Model) (hw : Positive r w) :
    Marked (table r h) (target r) (switches r w hw) (inkAt w.2.2) :=
  (painted_iff r h (s := w.2.1) (f := switches r w hw) (c := w.2.2) (g := inkAt w.2.2)
    (fun _ _ _ => rfl) (fun x => (ink_recover _ x).symm)).mp hw.2.2

theorem of_positive (r : Raw) (h : OK r) (w : Model) (hw : Positive r w) :
    Witness (table r h) (target r) w.1 :=
  ⟨hw.1, switches r w hw, switches_invol r w hw, inkAt w.2.2, ink_marked r h w hw⟩

namespace Enum

local instance movesDec (r : Raw) (d : ℕ) (s : Moves) : Decidable (MovesOK r d s) := by
  unfold MovesOK
  infer_instance

local instance paintDec (r : Raw) (d : ℕ) (s : Moves) (c : Paint) :
    Decidable (Painted r d s c) := by
  unfold Painted
  infer_instance

def trial (r : Raw) (d : ℕ) (s : Moves) : Option Model :=
  if 0 < d ∧ MovesOK r d s then
    ((paints (tuples d r.1)).find? (fun c => decide (Painted r d s c))).map (fun c => (d,s,c))
  else none

def atSize (r : Raw) (d : ℕ) : Option Model :=
  (moves r d).findSome? (trial r d)

theorem atSize_sound {r : Raw} {d : ℕ} {w : Model} (hw : atSize r d = some w) :
    w.1 = d ∧ Positive r w := by
  obtain ⟨_,s,_,_,hs,_⟩ := List.findSome?_eq_some_iff.mp hw
  unfold trial at hs
  split at hs
  · rename_i h
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hs
    have hpc := List.find?_some hc
    exact ⟨rfl,h.1,h.2,of_decide_eq_true hpc⟩
  · contradiction

theorem display_ok (r : Raw) {d : ℕ} {f : Switch r.1 r.2.2.1 d} (hf : Invol f) :
    MovesOK r d (display f) := by
  intro i hi x hx a ha
  let i' : Fin r.1 := ⟨i,hi⟩
  let x' : Fin r.2.2.1 := ⟨x,hx⟩
  let a' : Fin d := ⟨a,ha⟩
  change sw (display f) i' x' a' < d ∧ sw (display f) i' x' (sw (display f) i' x' a') = a'
  rw [sw_display,sw_display,hf i' x' a']
  exact ⟨(f i' x' a').isLt,rfl⟩

theorem atSize_complete (r : Raw) (h : OK r) (d : ℕ)
    (hw : Witness (table r h) (target r) d) : (atSize r d).isSome = true := by
  obtain ⟨hd,f,hf,g,hg⟩ := hw
  have hp := (painted_iff r h (sw_display f) (ink_view hd g)).mpr hg
  have ht : (trial r d (display f)).isSome = true := by
    rw [trial,ite_eq_left ⟨hd,display_ok r hf⟩,Option.isSome_map,List.find?_isSome]
    exact ⟨_, view_mem hd g, decide_eq_true hp⟩
  rw [Option.isSome_iff_ne_none]
  intro e
  have hh := List.findSome?_eq_none_iff.mp e _ (display_mem r f)
  rw [hh] at ht
  contradiction

theorem atSize_spec (r : Raw) (h : OK r) (d : ℕ) :
    (atSize r d).isSome = true ↔ Witness (table r h) (target r) d := by
  refine ⟨?_,atSize_complete r h d⟩
  intro hs
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨rfl,hp⟩ := atSize_sound hw
  exact of_positive r h w hp

open Primrec
variable {A U V : Type} [Primcodable A] [Primcodable U] [Primcodable V]

theorem findP {l : A → List U} {p : A → U → Bool} (hl : Primrec l) (hp : Primrec₂ p) :
    Primrec fun a => (l a).find? (p a) :=
  (list_getElem?.comp hl (list_findIdx hl hp)).of_eq fun _ =>
    List.find?_eq_getElem?_findIdx.symm

theorem findSomeP {l : A → List U} {f : A → U → Option V} (hl : Primrec l)
    (hf : Primrec₂ f) : Primrec fun a => (l a).findSome? (f a) := by
  let step (a : A) (u : U × Option V) : Option V := Option.casesOn (f a u.1) u.2 some
  have hp : Primrec₂ step := by
    unfold Primrec₂ step
    exact option_casesOn (hf.comp fst (fst.comp snd)) (snd.comp snd) (option_some.comp snd).to₂
  refine (list_foldr hl (const none) hp).of_eq ?_
  intro a
  induction l a with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons,ih]
    cases h : f a x <;> simp [step,List.findSome?,h]

theorem trialP {r : A → Raw} {d : A → ℕ} {s : A → Moves}
    (hr : Primrec r) (hd : Primrec d) (hs : Primrec s) :
    Primrec fun a => trial (r a) (d a) (s a) := by
  unfold trial
  apply Primrec.ite (.and (nat_lt.comp (const 0) hd) (PR.movesP hr hd hs)) _ (const none)
  apply option_map
  · apply findP (paintsP.comp (PR.tuplesP.comp hd (fst.comp hr)))
    exact (PR.paintP (hr.comp fst) (hd.comp fst) (hs.comp fst) snd).decide.to₂
  · exact ((hd.comp fst).pair ((hs.comp fst).pair snd)).to₂

theorem atSizeP : Primrec₂ atSize := by
  unfold Primrec₂ atSize
  apply findSomeP (movesP.comp fst snd)
  exact (trialP (fst.comp fst) (snd.comp fst) snd).to₂

end Enum
end XG.Size

