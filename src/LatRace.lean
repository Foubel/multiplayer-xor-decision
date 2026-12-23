import LatCharacter

/-! Search both sides in parallel, without computing the threshold.
At stage d we look for an exact lift of word length d and for a
separating character at modulus d+2. The two outcomes are disjoint. -/
namespace XG.Lat.Query
open Cyclic.Code
open Wire (Word Vec erase)

def wordAt (a : Data) (n : ℕ) : Option Word :=
  Size.Visit.rows (Size.Visit.elems (Check.alphabet a.1)) n
    (fun l => if Accepts a l then some l else none)

theorem wordAt_eq (a : Data) (n : ℕ) :
    wordAt a n = (Size.Enum.rows (Check.alphabet a.1) n).find?
      (fun l => decide (Accepts a l)) := by
  rw [wordAt,Size.Visit.rows_eq (Check.alphabet a.1) _ (Size.Visit.elems (Check.alphabet a.1))
    (fun _ => rfl),← Size.Visit.find_eq]
  simp

theorem wordAt_sound {a : Data} {d : ℕ} {l : Word} (hl : wordAt a d = some l) :
    l.length = d ∧ Accepts a l := by
  rw [wordAt_eq] at hl
  have hh := List.find?_some hl
  exact ⟨(Size.Enum.rows_shape (List.mem_of_find?_eq_some hl)).1,
    of_decide_eq_true hh⟩

theorem wordAt_complete {a : Data} {l : Word} (hl : Accepts a l) :
    (wordAt a l.length).isSome = true := by
  have hm := Size.Enum.rows_mem l.get fun i => Check.alphabet_mem a.1 (l.get i)
    (hl.1 _ (List.get_mem _ _))
  rw [List.ofFn_get] at hm
  rw [wordAt_eq,List.find?_isSome]
  exact ⟨l,hm,decide_eq_true hl⟩

def Stop (a : Data) (d : ℕ) :=
  (wordAt a d).isSome = true ∨ (separator a (d+2)).isSome = true
instance (a : Data) (d : ℕ) : Decidable (Stop a d) := by unfold Stop; infer_instance

theorem halts (a : Data) (h : OK a) : ∃ d, Stop a d := by
  obtain ⟨a,l⟩ := a
  obtain ⟨u,rfl⟩ := Wire.lift_list (m := a.2.1) l h.2
  by_cases hv : vector u ∈ relations (table a h.1)
  · obtain ⟨w,hw⟩ := (found_iff a h.1 u).mpr hv
    exact ⟨_,Or.inl (wordAt_complete hw)⟩
  · obtain ⟨d,hd⟩ := (missing_iff a h.1 u).mpr hv
    exact ⟨d,Or.inr hd⟩

def stage (a : Data) : ℕ := if h : OK a then Nat.find (halts a h) else 0

theorem stage_spec {a : Data} (h : OK a) : Stop a (stage a) := by
  rw [stage,dite_eq_left h]
  exact Nat.find_spec (halts a h)

theorem stage_le {a : Data} (h : OK a) {d : ℕ} (hd : Stop a d) : stage a ≤ d := by
  rw [stage,dite_eq_left h]
  exact Nat.find_min' (halts a h) hd

abbrev Result := Option Word × Option (ℕ × Vec)

def maybeAt (a : Data) (d : ℕ) : Result :=
  if OK a then
    match wordAt a d with
    | some w => (some w,none)
    | none => (none,(separator a (d+2)).map (fun v => (d+2,v)))
  else (none,none)

def query (a : Data) : Result := maybeAt a (stage a)

theorem malformed {a : Data} (h : ¬ OK a) : query a = (none,none) := by
  simp [query,maybeAt,h]

theorem present (a : Data) (h : OK a) :
    (∃ w, query a = (some w,none) ∧ Accepts a w ∧
      ∀ v, Accepts a v → w.length ≤ v.length) ∨
    (∃ r v, query a = (none,some (r,v)) ∧ 2 ≤ r ∧ separator a r = some v ∧
      ∀ d, 2 ≤ d → (separator a d).isSome = true → r ≤ d) := by
  rw [query,maybeAt,ite_eq_left h]
  cases e : wordAt a (stage a) with
  | some w =>
    obtain ⟨hw,h₁⟩ := wordAt_sound e
    exact .inl ⟨w,rfl,h₁,fun v hv => hw.trans_le (stage_le h (.inl (wordAt_complete hv)))⟩
  | none =>
    have H := (stage_spec h).resolve_left (by simp [e])
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp H
    rw [hv]
    refine .inr ⟨stage a+2,v,rfl,by omega,hv,?_⟩
    intro d hd hs
    have H' : stage a ≤ d-2 := stage_le h (.inr (by rwa [Nat.sub_add_cancel hd]))
    omega

#print axioms halts
#print axioms present
end XG.Lat.Query
