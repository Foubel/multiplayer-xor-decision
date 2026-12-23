import WirePrimBase
import CostRAMInput

/-! Primitive-recursive, length-parametric readers for the literal wire
format of the bit-cost programs. This module is independent of the
abstract RAM interpreter. -/
namespace XG.Stream
open Bits.Wire Primrec

variable {A B : Type} [Primcodable A] [Primcodable B]

def tab (n : ℕ) (f : ℕ → B) : List B := (List.range n).map f

omit [Primcodable B] in
theorem tab_eq {n : ℕ} (f : ℕ → B) : tab n f = List.ofFn (fun i : Fin n => f i.val) := by
  apply List.ext_getElem (by simp [tab])
  simp [tab]

theorem tabP {n : A → ℕ} {f : A → ℕ → B} (hn : Primrec n)
    (hf : Primrec fun z : A × ℕ => f z.1 z.2) : Primrec fun a => tab (n a) (f a) :=
  list_map (list_range.comp hn) hf.to₂

theorem atP {l : A → List Bool} {i : A → ℕ} (hl : Primrec l) (hi : Primrec i) :
    Primrec fun a => ((l a)[i a]?).getD false :=
  ((list_getD false).comp hl hi).of_eq (fun _ => List.getD_eq_getElem?_getD)

theorem readP {l : A → List Bool} {pos w : A → ℕ} (hl : Primrec l)
    (hp : Primrec pos) (hw : Primrec w) :
    Primrec fun a => read (l a) (pos a) (w a) := by
  have ht : Primrec fun a => takeBits (l a) (pos a) (w a) := by
    refine (tabP (f := fun a i => ((l a)[pos a + i]?).getD false)
      hw (atP (hl.comp fst) (nat_add.comp (hp.comp fst) snd))).of_eq ?_
    intro z
    rw [tab_eq]
    rfl
  have hf : Primrec₂ feed := (nat_add.comp (nat_add.comp fst fst)
    ((dom_bool Bool.toNat).comp snd)).to₂
  exact list_foldl (h := fun _ p => feed p.1 p.2) ht (.const 0)
    (hf.comp (fst.comp snd) (snd.comp snd)).to₂

theorem countP : Primrec count := by
  have h : Primrec₂ countStep := by
    suffices hs : Primrec (fun p : (ℕ × Bool) × Bool => countStep p.1 p.2) from hs.to₂
    have he : Primrec (fun p : (ℕ × Bool) × Bool => bif p.1.2 then
        (bif p.2 then (p.1.1 + 1,true) else (p.1.1,false)) else p.1) :=
      (snd.comp fst).cond (snd.cond ((nat_add.comp (fst.comp fst) (.const 1)).pair (.const _))
        ((fst.comp fst).pair (.const _))) fst
    exact he.of_eq (by rintro ⟨⟨a,_|_⟩,_|_⟩ <;> rfl)
  exact fst.comp (list_foldl (h := fun _ p => countStep p.1 p.2) .id (.const (0,true))
    (h.comp (fst.comp snd) (snd.comp snd)).to₂)

theorem powers : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

def preface (k : ℕ) (l : List Bool) := header k ++ l
def dispatch (f : ℕ → List Bool → Bool) (l : List Bool) :=
  f (count l) (l.drop (count l + 1))

theorem dispatchP {f : ℕ → List Bool → Bool} (hf : Primrec₂ f) :
    Primrec (dispatch f) :=
  hf.comp countP (list_drop.comp (nat_add.comp countP (.const 1)) .id)

theorem dispatch_preface (f : ℕ → List Bool → Bool) (k : ℕ) (l : List Bool) :
    dispatch f (preface k l) = f k l := by
  have he : (header k).length = k+1 := by simp [header]
  rw [dispatch,preface,count,counted_header,← he,List.drop_left]

end XG.Stream
