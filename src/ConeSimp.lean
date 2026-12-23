import ConeFin
import ConeEdge
import ConeDepth

/-! Raccord des noyaux de tableaux aux cônes multiplicatifs. -/
namespace XG.Grid
noncomputable section
variable {k m n : ℕ} (q : Table k m n) (T : Finset (Fin k))

private def clock (i : Fin 2) : Bool := decide (i.val = 1)

/-- Les sommets du noyau se joignent à l'unité dans le même noyau. -/
theorem conn (x : K q T (Fin 1)) :
    ∃ e : K q T (Fin 2), pullA q T T (skip 0 0) e = 1 ∧ pullA q T T (skip 0 1) e = x := by
  let v := vertex q 0 x.1
  have eq : const q (Fin 1) v = x.1 := by
    unfold v vertex
    rw [← pull_at]
    rw [show (fun _ : Fin 1 => (0 : Fin 1)) = id from funext (fun _ => Subsingleton.elim _ _),
        pull_id]
  have pv : proj q T v = proj q T 1 := ((mem_A.mp x.2).2 _).trans (map_one _).symm
  obtain ⟨z,hz,_,e₀,e₁⟩ := edge q (all_one v) (all_one 1) pv
  have kz : z ∈ K q T Bool :=
    A_of_eval hz (Finset.Subset.refl _) (fun _ => true) ((congrArg (proj q T) e₁).trans (map_one _))
  refine ⟨⟨pull q clock z, pull_A _ kz⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · change pull q (skip 0 0) (pull q clock z) = 1
    have e : clock ∘ skip 0 0 = fun _ => true := by
      funext a
      rw [show a = 0 by omega]
      rfl
    rw [pull_comp, e, pull_at, show eval q (fun _ => true) z = 1 from e₁, map_one]
  · change pull q (skip 0 1) (pull q clock z) = x.1
    have e : clock ∘ skip 0 1 = fun _ => false := by
      funext a
      rw [show a = 0 by omega]
      rfl
    rw [pull_comp, e, pull_at, show eval q (fun _ => false) z = v from e₀, eq]

abbrev BK (d : ℕ) := K q T (Fin (d+1))

def ops : SimpOps (fun d => BK q T d) where
  d d i := pullA q T T (skip d i)
  s d i := pullA q T T (foldAt d i)
  conn := conn q T
  id0 d i hi u := by
    apply Subtype.ext
    change pull q (skip d i) (pull q (foldAt d i) u.1) = u.1
    rw [pull_comp, foldAt_skip0 d i hi, pull_id]
  id1 d i hi u := by
    apply Subtype.ext
    change pull q (skip d (i+1)) (pull q (foldAt d i) u.1) = u.1
    rw [pull_comp, foldAt_skip1 d i hi, pull_id]
  dd d i j hij _ u := by
    apply Subtype.ext
    change pull q (skip d i) (pull q (skip (d+1) (j+1)) u.1) =
      pull q (skip d j) (pull q (skip (d+1) i) u.1)
    rw [pull_comp, pull_comp, skip_skip _ _ _ hij]
  lt d i j hij hj u := by
    apply Subtype.ext
    change pull q (skip (d+1) i) (pull q (foldAt (d+1) j) u.1) =
      pull q (foldAt d (j-1)) (pull q (skip d i) u.1)
    rw [pull_comp, pull_comp, foldAt_lt _ _ _ hij hj]
  gt d i j hij hi u := by
    apply Subtype.ext
    change pull q (skip (d+1) (i+1)) (pull q (foldAt (d+1) j) u.1) =
      pull q (foldAt d j) (pull q (skip d i) u.1)
    rw [pull_comp, pull_comp, foldAt_gt _ _ _ hij hi]

def BKbasis (d : ℕ) :
    FreeGroupBasis (Index q T T (Fin (d+1))) (BK q T d) :=
  FreeGroupBasis.ofRepr (basis q (Finset.Subset.refl T) (Fin (d+1))).symm

theorem BKface (d i : ℕ) (_hi : i ≤ d+1) (x : Index q T T (Fin (d+2))) :
    (ops q T).d d i (BKbasis q T (d+1) x) = 1 ∨
    ∃ y, (ops q T).d d i (BKbasis q T (d+1) x) = BKbasis q T d y :=
  basis_pull q (Finset.Subset.refl T) (skip d i) x

end
end XG.Grid
