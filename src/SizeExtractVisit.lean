import SizeSearchFormat

/-!
Depth-first row traversal. The order agrees with the finite
enumerations employed for the primitive recursion proofs. A row is
passed to its consumer without building the list of all rows.
-/

namespace XG.Size.Visit
open Wire

variable {α β γ : Type}

def elems (a : List α) (f : α → Option γ) := a.findSome? f

def rows (run : (α → Option γ) → Option γ) : ℕ → (List α → Option γ) → Option γ
  | 0, f => f []
  | n+1, f => run (fun x => rows run n (fun v => f (x::v)))

theorem flat_find (a : List α) (g : α → List β) (f : β → Option γ) :
    (a.flatMap g).findSome? f = a.findSome? (fun x => (g x).findSome? f) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.flatMap_cons,List.findSome?_append,ih,List.findSome?_cons]
    cases (g x).findSome? f <;> rfl

theorem rows_eq (a : List α) (n : ℕ)
    (run : (α → Option γ) → Option γ) (hr : ∀ f, run f = a.findSome? f)
    (f : List α → Option γ) :
    rows run n f = (Enum.rows a n).findSome? f := by
  induction n generalizing f with
  | zero => change f [] = List.findSome? f [[]]; rw [List.findSome?_singleton]
  | succ n ih =>
    change rows run (n+1) f =
      (a.flatMap (fun x => (Enum.rows a n).map (fun v => x::v))).findSome? f
    simp only [rows,hr,ih,flat_find,List.findSome?_map,Function.comp_def]

theorem find_eq (a : List α) (p : α → Bool) :
    (a.findSome? (fun x => if p x then some x else none)) = a.find? p := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.findSome?_cons,List.find?_cons,ih]
    cases p x <;> rfl

theorem filter_find (a : List α) (p : α → Bool) (f : α → Option γ) :
    (a.filter p).findSome? f = a.findSome? (fun x => if p x then f x else none) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.filter_cons,List.findSome?_cons]
    cases hp : p x <;> simp [ih,List.findSome?_cons]

theorem find_congr {f g : α → Option γ} (a : List α)
    (h : ∀ x ∈ a, f x = g x) : a.findSome? f = a.findSome? g := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.forall_mem_cons] at h
    rw [List.findSome?_cons,List.findSome?_cons,h.1,ih h.2]

private theorem filter_step (a : List α) (b : List (List α)) (p : α → Bool) :
    ((a.filter p).flatMap fun x => (b.filter (fun v => v.all p)).map (fun v => x::v)) =
      (a.flatMap fun x => b.map (fun v => x::v)).filter (fun v => v.all p) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    rw [List.filter_cons,List.flatMap_cons,List.filter_append,← ih]
    cases hp : p x <;> simp [List.filter_map,hp,Function.comp_def]

theorem filter_rows (a : List α) (n : ℕ) (p : α → Bool) :
    Enum.rows (a.filter p) n = (Enum.rows a n).filter (fun v => v.all p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((a.filter p).flatMap fun x => (Enum.rows (a.filter p) n).map (fun v => x::v)) =
      (a.flatMap fun x => (Enum.rows a n).map (fun v => x::v)).filter (fun v => v.all p)
    rw [ih,filter_step]

def validRow (d : ℕ) (v : Vec) : Bool :=
  decide (∀ a < d, v.getD a 0 < d ∧ v.getD (v.getD a 0) 0 = a)

def moves (r : Raw) (d : ℕ) (f : Moves → Option γ) : Option γ :=
  let a := (tuples d d).filter (validRow d)
  rows (rows (elems a) r.2.2.1) r.1 f

theorem valid_moves (r : Raw) (d : ℕ) (s : Moves) (hs : s ∈ Enum.moves r d)
    (h : MovesOK r d s) : (s.all fun t => t.all (validRow d)) = true := by
  refine List.all_eq_true.mpr (fun t ht => List.all_eq_true.mpr ?_)
  intro v hv
  obtain ⟨hl,hm⟩ := Enum.rows_shape hs
  obtain ⟨hl',_⟩ := Enum.rows_shape (hm t ht)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ht
  obtain ⟨x,hx,he'⟩ := List.mem_iff_getElem.mp hv
  have hh := h i (by omega) x (by omega)
  simp only [sw,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
    he,List.getElem?_eq_getElem hx,he'] at hh
  simpa [validRow,List.getD_eq_getElem?_getD] using hh

theorem moves_eq (r : Raw) (d : ℕ) (f : Moves → Option γ)
    (hf : ∀ s ∈ Enum.moves r d, f s ≠ none → MovesOK r d s) :
    moves r d f = (Enum.moves r d).findSome? f := by
  let a := (tuples d d).filter (validRow d)
  have he (g : List Vec → Option γ) :
      rows (elems a) r.2.2.1 g = (Enum.rows a r.2.2.1).findSome? g :=
    rows_eq a _ _ (fun _ => rfl) g
  rw [moves,rows_eq (Enum.rows a r.2.2.1) _ _ he]
  unfold a
  rw [filter_rows,filter_rows,filter_find]
  apply find_congr
  intro s hs
  by_cases hh : f s = none
  · simp [hh]
  · exact ite_eq_left (valid_moves r d s hs (hf s hs hh))

end XG.Size.Visit

