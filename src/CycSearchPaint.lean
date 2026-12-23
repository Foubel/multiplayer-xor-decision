import CycSearchVisit

/-! Backtracking over partial colourings. The test only discards a
prefix when an equation between two assigned entries already fails.
In particular, an unassigned entry and an assigned zero amplitude
are distinguished by the outer option returned by lookup. -/
namespace XG.Cyclic.Code.Visit
open Wire (Vec Moves tuples)
open Size.Visit (flat_find find_congr find_eq)

variable (a : Raw) (d : ℕ) (s : Moves)

def fits (p : Paint) (v : Vec) : Bool :=
  (List.range a.2.1).all fun e =>
    match p.lookup (Wire.update (base a) s e v) with
    | none => true
    | some b => b.map (fun x => x % modulus a) == (ink a p v).map (shift a e)

private theorem ink_append {p : Paint} {v : Vec} {b : Option ℕ} (q : Paint)
    (h : p.lookup v = some b) :
    ink a (p++q) v = b.map (fun x => x % modulus a) := by
  simp [ink, value, List.lookup_append, h]

theorem fits_of_painted (p q : Paint) (v : Vec) (b : Option ℕ)
    (hv : v ∈ tuples d a.1) (hp : Painted a d s (p ++ [(v,b)] ++ q)) :
    fits a s (p ++ [(v,b)]) v = true := by
  let c := p ++ [(v,b)]
  have he : ink a (c++q) v = ink a c v := by
    have hh : ∃ t, c.lookup v = some t := by
      simp only [c, List.lookup_append, List.lookup_cons_self]
      cases p.lookup v <;> exact ⟨_,rfl⟩
    obtain ⟨t,ht⟩ := hh
    rw [ink_append a q ht]
    simp [ink,value,ht]
  apply List.all_eq_true.mpr
  intro e h
  have hh : ink a (c++q) (Wire.update (base a) s e v) =
      (ink a (c++q) v).map (shift a e) := hp.2 e (List.mem_range.mp h) v hv
  change (match c.lookup (Wire.update (base a) s e v) with
    | none => true
    | some y => y.map (fun x => x % modulus a) == (ink a c v).map (shift a e)) = true
  cases h' : c.lookup (Wire.update (base a) s e v) with
  | none => rfl
  | some y =>
    rw [ink_append a q h',he] at hh
    exact beq_iff_eq.mpr hh

def paint : List Vec → Paint → Option Paint
  | [], p => if Painted a d s p then some p else none
  | v::vs,p => (Enum.colors (modulus a)).findSome? fun b =>
    let q := p ++ [(v,b)]
    if fits a s q v then paint vs q else none

theorem paint_eq (vs : List Vec) (p : Paint) (hv : ∀ v ∈ vs, v ∈ tuples d a.1) :
    paint a d s vs p =
      (Enum.paints (modulus a) vs).findSome? (fun q =>
        if Painted a d s (p ++ q) then some (p ++ q) else none) := by
  induction vs generalizing p with
  | nil => simp [paint,Enum.paints]
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    have he : Enum.paints (modulus a) (v::vs) =
        (Enum.colors (modulus a)).flatMap (fun b =>
          (Enum.paints (modulus a) vs).map (fun q => (v,b)::q)) := rfl
    rw [paint, he, flat_find]
    apply find_congr
    intro b _
    rw [List.findSome?_map]
    by_cases h : fits a s (p ++ [(v,b)]) v = true
    · simp [h,ih _ hv.2,Function.comp_def]
    · rw [ite_eq_right h]
      symm
      apply List.findSome?_eq_none_iff.mpr
      intro q _
      apply ite_eq_right
      intro hh
      apply h
      apply fits_of_painted a d s p q v b hv.1
      simpa using hh


theorem paint_full :
    paint a d s (tuples d a.1) [] =
      (Enum.paints (modulus a) (tuples d a.1)).find? (fun c => decide (Painted a d s c)) := by
  rw [paint_eq _ _ _ _ _ (fun _ h => h),← find_eq]
  simp

def trial : Option Model :=
  if 0 < d ∧ MovesOK a d s then
    (paint a d s (tuples d a.1) []).map (fun c => (d,s,c))
  else none

theorem trial_eq : trial a d s = Enum.trial a d s := by
  rw [trial,paint_full]
  rfl

def atSize : Option Model := moves a d (trial a d)

theorem atSize_eq : atSize a d = Enum.atSize a d := by
  have ht : trial a d = Enum.trial a d := funext (trial_eq a d)
  rw [atSize,ht,moves_eq]
  · rfl
  · intro s _ h
    unfold Enum.trial at h
    split at h
    · exact (by assumption : 0 < d ∧ MovesOK a d s).2
    · contradiction

theorem atSize_spec (a : Raw) (h : OK a) (d : ℕ) :
    (atSize a d).isSome = true ↔ Witness (table a h) (target a) d := by
  rw [atSize_eq,Enum.atSize_spec a h]

theorem atSizeP : Primrec₂ atSize :=
  Enum.atSizeP.of_eq fun a d => (atSize_eq a d).symm

end XG.Cyclic.Code.Visit
