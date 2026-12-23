import ConeTableDef
import ConeDef

/-! Programme de la borne de relèvement du §9. Les blocs sont énumérés par
sous-listes, triés par cardinal décroissant. Les frais sont calculés dans
l'ordre inverse des opérations. -/
namespace XG.Grid
variable {k r : ℕ} {M P : Finset (Fin k)}

def subsets : List (Fin k) → List (Finset (Fin k))
  | [] => [∅]
  | i :: l => let s := subsets l
              s ++ s.map (insert i)

theorem mem_subsets (l : List (Fin k)) (h : ∀ i ∈ M, i ∈ l) : M ∈ subsets l := by
  induction l generalizing M with
  | nil =>
    have e : M = ∅ := by
      exact Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => List.not_mem_nil (h i hi))
    simp [subsets,e]
  | cons i l ih =>
    rw [subsets,List.mem_append]
    by_cases hi : i ∈ M
    · refine Or.inr (List.mem_map.mpr ⟨M.erase i, ih ?_, Finset.insert_erase hi⟩)
      intro j hj
      obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
      exact (List.mem_cons.mp (h j hj)).resolve_left ne
    · refine Or.inl (ih ?_)
      intro j hj
      exact (List.mem_cons.mp (h j hj)).resolve_left (fun e => hi (e ▸ hj))

def blocks (k r : ℕ) : List (Finset (Fin k)) :=
  ((subsets (List.finRange k)).filter (fun S => decide (r ≤ S.card))).mergeSort
    (fun S T => decide (T.card ≤ S.card))

theorem mem_blocks : M ∈ blocks k r ↔ r ≤ M.card := by
  rw [blocks,List.mem_mergeSort,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨mem_subsets _ (fun i _ => List.mem_finRange i),h⟩⟩

theorem order_blocks (k r : ℕ) :
    (blocks k r).Pairwise (fun S T => T.card ≤ S.card) := by
  unfold blocks
  apply List.Pairwise.imp (R := fun (S T : Finset (Fin k)) => decide (T.card ≤ S.card) = true)
    (fun {_ _} h => of_decide_eq_true h)
  apply List.pairwise_mergeSort
  · intro a b c
    simp only [decide_eq_true_eq]
    exact fun h g => g.trans h
  · intro a b
    simp only [Bool.or_eq_true,decide_eq_true_eq]
    exact Nat.le_total _ _

/-- Profondeur d'entrée pour `d` incréments, à partir de la couche ℓ. -/
def ticks (M : Finset (Fin k)) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | d+1, ℓ, b => price M ℓ (ticks M d (ℓ+1) b)

def blockCost (M : Finset (Fin k)) (b : ℕ) := ticks M (b-1) 1 b

def phaseCost (k r h : ℕ) :=
  (blocks k r).foldr blockCost (coneQ (r-2) h)

def runCost (k : ℕ) : ℕ → ℕ → ℕ
  | 0, h => h
  | d+1, h => runCost k d (phaseCost k (d+3) h)

/-- N(k,t) du théorème. -/
def bound (k t : ℕ) := runCost k (k-2) t

theorem price_ge (M : Finset (Fin k)) {ℓ : ℕ} (h : 1 ≤ ℓ) (b : ℕ) : b ≤ price M ℓ b := by
  have hc : 1 ≤ colors M := Nat.le_max_left _ _
  have hx : b ≤ ℓ * (b * colors M) := by
    simpa using Nat.mul_le_mul h (Nat.mul_le_mul (Nat.le_refl b) hc)
  exact hx.trans (Nat.le_add_left _ _)

theorem ticks_ge (M : Finset (Fin k)) (d : ℕ) {ℓ : ℕ} (h : 1 ≤ ℓ) (b : ℕ) :
    b ≤ ticks M d ℓ b := by
  induction d generalizing ℓ with
  | zero => exact le_rfl
  | succ d ih =>
    rw [ticks]
    exact (ih (show 1 ≤ ℓ+1 by omega)).trans (price_ge M h _)

theorem block_ge (M : Finset (Fin k)) (b : ℕ) : b ≤ blockCost M b :=
  ticks_ge M (b-1) (le_refl 1) b

theorem fold_ge (l : List (Finset (Fin k))) (b : ℕ) : b ≤ l.foldr blockCost b := by
  induction l with
  | nil => exact le_rfl
  | cons M l ih => exact ih.trans (block_ge M _)

theorem phase_ge (k r h : ℕ) : h ≤ phaseCost k r h :=
  (coneQ_ge _ _).trans (fold_ge _ _)

theorem run_ge (k d h : ℕ) : h ≤ runCost k d h := by
  induction d generalizing h with
  | zero => exact le_rfl
  | succ d ih => exact (phase_ge k (d+3) h).trans (ih _)

theorem bound_ge (k h : ℕ) : h ≤ bound k h := run_ge k (k-2) h

end XG.Grid
