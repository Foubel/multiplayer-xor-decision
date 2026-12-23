import SizeExtractVisit

/-!
A prefix of the paint table is discarded as soon as the new value
violates an equation with another value already assigned. The proof
only uses that a lookup successful in a prefix is unchanged by appending
a suffix. Thus the output is exactly that of the exhaustive list search.
-/

namespace XG.Size.Visit
open Wire

variable (r : Raw) (d : ℕ) (s : Moves)

local instance movesDec (s : Moves) : Decidable (MovesOK r d s) := by
  unfold MovesOK
  infer_instance

local instance paintDec (c : Paint) : Decidable (Painted r d s c) := by
  unfold Painted
  infer_instance

def fits (p : Paint) (v : Vec) : Bool :=
  (List.range r.2.1).all fun e =>
    match p.lookup (update r s e v) with
    | none => true
    | some b => b == (ink p v).map (fun x => sign r e ^^ x)

private theorem ink_append {p : Paint} {v : Vec} {b : Option Bool} (q : Paint)
    (h : p.lookup v = some b) : ink (p++q) v = b := by
  simp [ink,List.lookup_append,h]

theorem fits_of_painted (p q : Paint) (v : Vec) (b : Option Bool)
    (hv : v ∈ tuples d r.1) (hp : Painted r d s (p ++ [(v,b)] ++ q)) :
    fits r s (p ++ [(v,b)]) v = true := by
  let c := p ++ [(v,b)]
  have he : ink (c++q) v = ink c v := by
    have hh : ∃ t, c.lookup v = some t := by
      simp only [c,List.lookup_append,List.lookup_cons_self]
      cases p.lookup v <;> exact ⟨_,rfl⟩
    obtain ⟨t,ht⟩ := hh
    rw [ink_append q ht]
    simp [ink,ht]
  apply List.all_eq_true.mpr
  intro e h
  have hh : ink (c++q) (update r s e v) = (ink (c++q) v).map (fun x => sign r e ^^ x) :=
    hp.2 e (List.mem_range.mp h) v hv
  change (match c.lookup (update r s e v) with
    | none => true
    | some y => y == (ink c v).map (fun x => sign r e ^^ x)) = true
  cases h' : c.lookup (update r s e v) with
  | none => rfl
  | some y =>
    rw [ink_append q h',he] at hh
    exact beq_iff_eq.mpr hh

def paint : List Vec → Paint → Option Paint
  | [], p => if Painted r d s p then some p else none
  | v::vs,p => Enum.colors.findSome? fun b =>
    let q := p ++ [(v,b)]
    if fits r s q v then paint vs q else none

theorem paint_eq (vs : List Vec) (p : Paint) (hv : ∀ v ∈ vs, v ∈ tuples d r.1) :
    paint r d s vs p =
      (Enum.paints vs).findSome? (fun q =>
        if Painted r d s (p ++ q) then some (p ++ q) else none) := by
  induction vs generalizing p with
  | nil => simp [paint,Enum.paints]
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    have he : Enum.paints (v::vs) =
        Enum.colors.flatMap (fun b => (Enum.paints vs).map (fun q => (v,b)::q)) := rfl
    rw [paint,he,flat_find]
    apply find_congr
    intro b _
    rw [List.findSome?_map]
    by_cases h : fits r s (p ++ [(v,b)]) v = true
    · simp [h,ih _ hv.2,Function.comp_def]
    · rw [ite_eq_right h]
      symm
      apply List.findSome?_eq_none_iff.mpr
      intro q _
      apply ite_eq_right
      intro hh
      apply h
      apply fits_of_painted r d s p q v b hv.1
      simpa using hh

theorem paint_full :
    paint r d s (tuples d r.1) [] =
      (Enum.paints (tuples d r.1)).find? (fun c => decide (Painted r d s c)) := by
  rw [paint_eq _ _ _ _ _ (fun _ h => h),← find_eq]
  simp

def trial : Option Model :=
  if 0 < d ∧ MovesOK r d s then
    (paint r d s (tuples d r.1) []).map (fun c => (d,s,c))
  else none

theorem trial_eq : trial r d s = Enum.trial r d s := by
  rw [trial,paint_full]
  rfl

def atSize : Option Model := moves r d (trial r d)

theorem atSize_eq : atSize r d = Enum.atSize r d := by
  have ht : trial r d = Enum.trial r d := funext (trial_eq r d)
  rw [atSize,ht,moves_eq]
  · rfl
  · intro s _ h
    unfold Enum.trial at h
    split at h
    · exact (by assumption : 0 < d ∧ MovesOK r d s).2
    · contradiction

end XG.Size.Visit

