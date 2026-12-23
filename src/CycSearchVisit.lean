import CycSearchEnum
import SizeExtractVisit

/-! Depth-first visit of valid switch tables only. It has exactly the
same result as the exhaustive primitive-recursive traversal. -/
namespace XG.Cyclic.Code.Visit
open Wire (Vec Moves tuples)
open Size.Visit (rows elems rows_eq filter_rows filter_find find_congr)

def validRow (r d : ℕ) (v : Vec) : Bool :=
  decide (∀ b < d, v.getD b 0 < d ∧
    Nat.rec (motive := fun _ => ℕ) b (fun _ z => v.getD z 0) r = b)

variable {γ : Type}

def moves (a : Raw) (d : ℕ) (f : Moves → Option γ) : Option γ :=
  let v := (tuples d d).filter (validRow (modulus a) d)
  rows (rows (elems v) a.2.2.1) a.1 f

theorem valid_moves (a : Raw) (d : ℕ) (s : Moves)
    (hs : s ∈ Size.Enum.moves (base a) d) (h : MovesOK a d s) :
    (s.all fun t => t.all (validRow (modulus a) d)) = true := by
  refine List.all_eq_true.mpr (fun t ht => List.all_eq_true.mpr ?_)
  intro v hv
  obtain ⟨hl,hm⟩ := Size.Enum.rows_shape hs
  obtain ⟨hl',_⟩ := Size.Enum.rows_shape (hm t ht)
  change s.length = a.1 at hl
  change t.length = a.2.2.1 at hl'
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨x,hx,he'⟩ := List.mem_iff_getElem.mp hv
  have hh := h i (by omega) x (by omega)
  simp only [turns, Wire.sw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, he, List.getElem?_eq_getElem hx, he'] at hh
  simpa [validRow, List.getD_eq_getElem?_getD] using hh

theorem moves_eq (a : Raw) (d : ℕ) (f : Moves → Option γ)
    (hf : ∀ s ∈ Size.Enum.moves (base a) d, f s ≠ none → MovesOK a d s) :
    moves a d f = (Size.Enum.moves (base a) d).findSome? f := by
  let v := (tuples d d).filter (validRow (modulus a) d)
  have he (g : List Vec → Option γ) :
      rows (elems v) a.2.2.1 g = (Size.Enum.rows v a.2.2.1).findSome? g :=
    rows_eq v _ _ (fun _ => rfl) g
  rw [moves, rows_eq (Size.Enum.rows v a.2.2.1) _ _ he]
  unfold v
  rw [filter_rows, filter_rows, filter_find]
  apply find_congr
  intro s hs
  by_cases hh : f s = none
  · simp [hh]
  · exact ite_eq_left (valid_moves a d s hs (hf s hs hh))

end XG.Cyclic.Code.Visit
