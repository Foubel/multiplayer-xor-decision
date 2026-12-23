import CycWireNegative
import SizeExtractVisit

/-!
Bounded search for a negative certificate. Stage d tries lengths
2d−1 and 2d, using explicit words over the signed clause alphabet.
-/

namespace XG.Cyclic.Code.Check
open Wire (Word)

def alphabet (r : Raw) : List (ℕ × Bool) :=
  (List.range r.2.1).flatMap (fun x => [(x,false),(x,true)])

theorem alphabet_mem (r : Raw) (x : ℕ × Bool) (h : x.1 < r.2.1) :
    x ∈ alphabet r := by
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr h,?_⟩
  rcases x with ⟨x,b⟩
  cases b <;> simp

def wordAt (r : Raw) (n : ℕ) : Option Word :=
  Size.Visit.rows (Size.Visit.elems (alphabet r)) n (fun l => if Negative r l then some l else none)

theorem wordAt_eq (r : Raw) (n : ℕ) :
    wordAt r n = (Size.Enum.rows (alphabet r) n).find? (fun l => decide (Negative r l)) := by
  rw [wordAt,Size.Visit.rows_eq (alphabet r) _ (Size.Visit.elems (alphabet r)) (fun _ => rfl),← Size.Visit.find_eq]
  simp

theorem wordAt_sound {r : Raw} {n : ℕ} {l : Word} (hl : wordAt r n = some l) :
    l.length = n ∧ Negative r l := by
  rw [wordAt_eq] at hl
  have hh := List.find?_some hl
  exact ⟨(Size.Enum.rows_shape (List.mem_of_find?_eq_some hl)).1,of_decide_eq_true hh⟩

theorem wordAt_complete {r : Raw} {l : Word} (hl : Negative r l) :
    (wordAt r l.length).isSome = true := by
  have hm := Size.Enum.rows_mem l.get fun i => alphabet_mem r (l.get i) (hl.1 _ (List.get_mem _ _))
  rw [List.ofFn_get] at hm
  rw [wordAt_eq,List.find?_isSome]
  exact ⟨l,hm,decide_eq_true hl⟩

def reject (r : Raw) (d : ℕ) : Option Word :=
  match wordAt r (2*d-1) with
  | none => wordAt r (2*d)
  | some l => some l

theorem reject_sound {r : Raw} {d : ℕ} {l : Word} (hl : reject r d = some l) :
    (l.length = 2*d-1 ∨ l.length = 2*d) ∧ Negative r l := by
  unfold reject at hl
  cases e : wordAt r (2*d-1) with
  | none =>
    rw [e] at hl
    have hh := wordAt_sound (n := 2*d) hl
    exact ⟨.inr hh.1,hh.2⟩
  | some w =>
    rw [e] at hl
    have e' : w = l := Option.some.inj hl
    subst w
    exact ⟨.inl (wordAt_sound e).1,(wordAt_sound e).2⟩

theorem reject_complete {r : Raw} {l : Word} (hl : Negative r l) :
    (reject r ((l.length+1)/2)).isSome = true := by
  let d := (l.length+1)/2
  have hh := wordAt_complete hl
  change (reject r d).isSome = true
  rw [reject]
  cases e : wordAt r (2*d-1) with
  | some => rfl
  | none =>
    rcases (show l.length = 2*d-1 ∨ l.length = 2*d by unfold d; omega) with h|h
    · rw [h,e] at hh
      contradiction
    · rwa [h] at hh

open Primrec

theorem alphabetP : Primrec alphabet := by
  unfold alphabet
  apply list_flatMap (list_range.comp (fst.comp snd))
  exact (list_cons.comp (snd.pair (const false))
    (list_cons.comp (snd.pair (const true)) (const []))).to₂

theorem wordAtP : Primrec₂ wordAt := by
  unfold Primrec₂
  simp only [wordAt_eq]
  exact Size.Enum.findP (Size.Enum.rowsP.comp (alphabetP.comp fst) snd)
    (PR.negativeP.decide.comp (fst.comp fst) snd).to₂

theorem rejectP : Primrec₂ reject := by
  let v : Raw × ℕ → ℕ := fun a => 2 * a.2
  have hv : Primrec v := nat_mul.comp (const 2) snd
  refine Primrec₂.mk <| (option_casesOn (wordAtP.comp fst (nat_sub.comp hv (const 1)))
    (wordAtP.comp fst hv) (option_some.comp snd).to₂).of_eq ?_
  intro a
  unfold v reject
  cases wordAt a.1 (2 * a.2 - 1) <;> rfl

 
#print axioms rejectP
#print axioms reject_complete
end XG.Cyclic.Code.Check


