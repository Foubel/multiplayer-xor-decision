import CycWirePrim
import SizeSearchDimension

/-! Primitive-recursive enumeration at each dimension. Move tables
are reused from the general finite-row enumeration. The colour alphabet
has one entry per residue and one additional unmarked entry. -/
namespace XG.Cyclic.Code.Enum
open Wire (Vec Moves vec in_vec tuples display)
open Size.Enum (moves movesP display_mem findP findSomeP)
variable {k d r : ℕ}

def colors (r : ℕ) : List (Option ℕ) := none :: (List.range r).map some

theorem color_mem [NeZero r] (b : Option (ZMod r)) : b.map ZMod.val ∈ colors r := by
  cases b with
  | none => exact List.mem_cons_self
  | some x =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_range.mpr (ZMod.val_lt x),rfl⟩)

def paints (r : ℕ) (vs : List Vec) : List Paint :=
  vs.foldr (fun v acc => (colors r).flatMap fun b => acc.map (fun c => (v,b)::c)) [[]]

theorem paints_mem [NeZero r] (vs : List Vec) (g : Vec → Option (ZMod r)) :
    vs.map (fun v => (v,(g v).map ZMod.val)) ∈ paints r vs := by
  induction vs with
  | nil => simp [paints]
  | cons v vs ih =>
    exact List.mem_flatMap.mpr ⟨_,color_mem (g v),List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem view_mem [NeZero r] (hd : 0 < d) (g : Mark k d r) :
    view hd g ∈ paints r (tuples d k) := by
  let f (v : Vec) : Fin k → Fin d := fun i =>
    ⟨v.getD i.val 0 % d, Nat.mod_lt _ hd⟩
  have inv (v : Vec) (hv : v ∈ tuples d k) : vec (f v) = v := by
    obtain ⟨x,rfl⟩ := in_vec hv
    suffices h : f (vec x) = x by rw [h]
    funext i
    apply Fin.ext
    exact (congrArg (· % d) (Wire.get_ofFn (fun j => (x j).val) i 0)).trans
      (Nat.mod_eq_of_lt (x i).isLt)
  have he : view hd g = (tuples d k).map fun v => (v,(g (f v)).map ZMod.val) := by
    rw [view, Wire.points, List.map_map]
    apply List.map_congr_left
    intro v hv
    change (vec (f v),(g (f v)).map ZMod.val) = _
    rw [inv v hv]
  rw [he]
  exact paints_mem _ (g ∘ f)

def trial (a : Raw) (d : ℕ) (s : Moves) : Option Model :=
  if 0 < d ∧ MovesOK a d s then
    ((paints (modulus a) (tuples d a.1)).find? (fun c => decide (Painted a d s c))).map
      (fun c => (d,s,c))
  else none

def atSize (a : Raw) (d : ℕ) : Option Model :=
  (moves (base a) d).findSome? (trial a d)

theorem atSize_sound {a : Raw} {w : Model} (hw : atSize a d = some w) :
    w.1 = d ∧ Positive a w := by
  obtain ⟨_,s,_,_,hs,_⟩ := List.findSome?_eq_some_iff.mp hw
  unfold trial at hs
  split at hs
  · rename_i h
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hs
    have hpc := List.find?_some hc
    exact ⟨rfl,h.1,h.2,of_decide_eq_true hpc⟩
  · contradiction

theorem atSize_complete (a : Raw) (h : OK a) (d : ℕ)
    (hw : Witness (table a h) (target a) d) : (atSize a d).isSome = true := by
  let : NeZero (modulus a) := nz a h
  obtain ⟨hd,f,hf,g,hg⟩ := hw
  have hp := (painted_iff a h (f := f) (Wire.sw_display f) (ink_view a h hd g)).mpr hg
  have ht : (trial a d (display f)).isSome = true := by
    rw [trial, ite_eq_left ⟨hd,display_ok a hf⟩, Option.isSome_map, List.find?_isSome]
    exact ⟨_, view_mem hd g, decide_eq_true hp⟩
  rw [Option.isSome_iff_ne_none]
  intro e
  have hh := List.findSome?_eq_none_iff.mp e _ (display_mem (base a) f)
  change trial a d (display f) = none at hh
  rw [hh] at ht
  contradiction

theorem atSize_spec (a : Raw) (h : OK a) (d : ℕ) :
    (atSize a d).isSome = true ↔ Witness (table a h) (target a) d := by
  refine ⟨?_,atSize_complete a h d⟩
  intro hs
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨rfl,hp⟩ := atSize_sound hw
  exact of_positive a h w hp

open Primrec
variable {A : Type} [Primcodable A]

theorem colorsP : Primrec colors :=
  list_cons.comp (const none) (list_map list_range (option_some.comp snd).to₂)

theorem paintsP : Primrec₂ paints := by
  unfold Primrec₂ paints
  refine list_foldr (h := fun a (u : Vec × List Paint) =>
    (colors a.1).flatMap fun b => u.2.map (fun c => (u.1,b)::c)) snd (const [[]]) ?_
  unfold Primrec₂
  apply list_flatMap (colorsP.comp (fst.comp fst))
  unfold Primrec₂
  apply list_map (snd.comp (snd.comp fst))
  exact (list_cons.comp
    ((fst.comp (snd.comp (fst.comp fst))).pair (snd.comp fst)) snd).to₂

theorem trialP {a : A → Raw} {d : A → ℕ} {s : A → Moves}
    (ha : Primrec a) (hd : Primrec d) (hs : Primrec s) :
    Primrec fun u => trial (a u) (d u) (s u) := by
  unfold trial
  apply Primrec.ite (.and (nat_lt.comp (const 0) hd) (PR.movesP ha hd hs)) _ (const none)
  apply option_map
  · apply findP (paintsP.comp (PR.modulusP.comp ha) (Wire.PR.tuplesP.comp hd (fst.comp ha)))
    exact (PR.paintP (ha.comp fst) (hd.comp fst) (hs.comp fst) snd).decide.to₂
  · exact ((hd.comp fst).pair ((hs.comp fst).pair snd)).to₂

theorem atSizeP : Primrec₂ atSize := by
  unfold Primrec₂ atSize
  apply findSomeP (movesP.comp (PR.baseP.comp fst) snd)
  exact (trialP (fst.comp fst) (snd.comp fst) snd).to₂

#print axioms atSize_spec
#print axioms atSizeP

end XG.Cyclic.Code.Enum
