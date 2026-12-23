import Mathlib.Data.Fin.Basic

/-! Applications des ensembles d'indices du simplexe fini.
Les valeurs hors des bornes d'indice des identités n'interviennent pas. -/
namespace XG.Grid
def skip (d i : ℕ) (x : Fin (d+1)) : Fin (d+2) :=
  ⟨if x.val < i then x.val else x.val+1, by split <;> omega⟩

def foldAt (d i : ℕ) (x : Fin (d+2)) : Fin (d+1) :=
  ⟨if x.val ≤ min i d then x.val else x.val-1, by split <;> omega⟩

theorem skip_omit (d i : ℕ) (x : Fin (d+1)) : (skip d i x).val ≠ i := by
  simp only [skip]
  split <;> omega

theorem skip_exists (d i : ℕ) (hi : i ≤ d+1) (x : Fin (d+2)) (h : x.val ≠ i) :
    ∃ y, skip d i y = x := by
  by_cases e : x.val < i
  · refine ⟨⟨x.val, by omega⟩, Fin.ext ?_⟩
    simp [skip,e]
  · refine ⟨⟨x.val-1,by omega⟩, Fin.ext ?_⟩
    simp only [skip]
    split <;> omega

theorem skip_skip (d i j : ℕ) (hij : i ≤ j) :
    skip (d+1) (j+1) ∘ skip d i = skip (d+1) i ∘ skip d j := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, skip]
  split_ifs <;> omega

theorem foldAt_skip0 (d i : ℕ) (hi : i ≤ d) :
    foldAt d i ∘ skip d i = id := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, skip, foldAt, id_eq, Nat.min_eq_left hi]
  split_ifs <;> omega

theorem foldAt_skip1 (d i : ℕ) (hi : i ≤ d) :
    foldAt d i ∘ skip d (i+1) = id := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, skip, foldAt, id_eq, Nat.min_eq_left hi]
  split_ifs <;> omega

theorem foldAt_lt (d i j : ℕ) (hij : i < j) (hj : j ≤ d+1) :
    foldAt (d+1) j ∘ skip (d+1) i = skip d i ∘ foldAt d (j-1) := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, skip, foldAt, Nat.min_eq_left hj,
    Nat.min_eq_left (show j-1 ≤ d by omega)]
  split_ifs <;> omega

theorem foldAt_gt (d i j : ℕ) (hij : j < i) (hi : i ≤ d+1) :
    foldAt (d+1) j ∘ skip (d+1) (i+1) = skip d i ∘ foldAt d j := by
  funext x
  apply Fin.ext
  simp only [Function.comp_apply, skip, foldAt, Nat.min_eq_left (show j ≤ d+1 by omega),
    Nat.min_eq_left (show j ≤ d by omega)]
  split_ifs <;> omega

end XG.Grid
