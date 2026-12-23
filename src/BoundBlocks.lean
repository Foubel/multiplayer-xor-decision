import ConeCost
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.Sort

/-!
Le calcul des frais ne regarde de chaque bloc que son cardinal.
On peut donc travailler avec des listes d'entiers en conservant toutes
les multiplicités. L'unicité de la liste décroissante justifie le passage
du tri fusion au tri par insertion.
-/

namespace XG.Grid
namespace Costs

variable {k : ℕ}

theorem mem_of_subsets {l : List (Fin k)} {M : Finset (Fin k)} (hM : M ∈ subsets l)
    {i : Fin k} (hi : i ∈ M) : i ∈ l := by
  induction l generalizing M with
  | nil =>
    simp [subsets] at hM
    simp [hM] at hi
  | cons j l ih =>
    rw [subsets, List.mem_append] at hM
    rcases hM with h | h
    · exact List.mem_cons.mpr (.inr (ih h hi))
    · obtain ⟨N, hn, rfl⟩ := List.mem_map.mp h
      exact List.mem_cons.mpr ((Finset.mem_insert.mp hi).imp_right (ih hn))

def sizes : ℕ → List ℕ
  | 0 => [0]
  | n+1 => sizes n ++ (sizes n).map Nat.succ

theorem map_subsets (l : List (Fin k)) (hl : l.Nodup) :
    (subsets l).map Finset.card = sizes l.length := by
  induction l with
  | nil => simp [subsets, sizes]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.length_cons, sizes, ← ih hl, subsets, List.map_append]
    congr 1
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro M hM
    exact Finset.card_insert_of_notMem (fun h => hi (mem_of_subsets hM h))

def bySize (k r : ℕ) : List ℕ :=
  ((sizes k).filter (fun a => decide (r ≤ a))).insertionSort (· ≥ ·)

theorem map_blocks (k r : ℕ) : (blocks k r).map Finset.card = bySize k r := by
  unfold bySize
  refine List.Perm.eq_of_pairwise' (r := (· ≥ ·)) ?_ (List.pairwise_insertionSort _ _) ?_
  · rw [List.pairwise_map]
    exact order_blocks k r
  · apply List.Perm.trans _ (List.perm_insertionSort _ _).symm
    unfold blocks
    refine ((List.mergeSort_perm _ _).map Finset.card).trans ?_
    have e := map_subsets _ (List.nodup_finRange k)
    rw [List.length_finRange] at e
    rw [← e, List.filter_map]
    exact List.Perm.refl _

open Primrec

theorem primrec_sizes : Primrec sizes := by
  have p : Primrec₂ (fun (_ : ℕ) (l : List ℕ) => l ++ l.map Nat.succ) :=
    Primrec₂.mk <| list_append.comp snd (list_map snd (succ.comp₂ .right))
  apply (nat_rec₁ [0] p).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ ++ List.map Nat.succ _ = _
    rw [ih, sizes]

theorem primrec_insert : Primrec₂ (List.orderedInsert ((· ≥ ·) : ℕ → ℕ → Prop)) := by
  let step (u : ℕ × List ℕ) (v : ℕ × List ℕ × List ℕ) :=
    if v.1 ≤ u.1 then u.1 :: v.1 :: v.2.1 else v.1 :: v.2.2
  have ps : Primrec₂ step := Primrec₂.mk <|
    Primrec.ite (nat_le.comp (fst.comp snd) (fst.comp fst))
      (list_cons.comp (fst.comp fst) (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd))))
      (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))
  apply Primrec₂.mk
  apply (list_rec snd (list_cons.comp fst (.const [])) ps).of_eq
  rintro ⟨x,l⟩
  dsimp only [step]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.orderedInsert_cons]
    simp only [ih]

theorem primrec_sort : Primrec (List.insertionSort ((· ≥ ·) : ℕ → ℕ → Prop)) :=
  list_foldr .id (.const []) (primrec_insert.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))

theorem primrec_bySize : Primrec₂ bySize :=
  Primrec₂.mk <| primrec_sort.comp <|
    nat_le.swap.listFilter.comp (primrec_sizes.comp fst) snd

end Costs
end XG.Grid

