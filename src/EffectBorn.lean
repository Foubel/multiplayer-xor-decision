import EffectBornSum

/-!
Les mesures projectives binaires donnent des mesures à effets positifs
sur le même espace. La probabilité est conservée pour chaque réponse.
L'égalité des scores est donc vraie pour tous les poids.
-/

namespace XG.Effect
noncomputable section

open scoped InnerProductSpace
variable {k m n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private def Compress (P : V →L[ℂ] V) : Prop :=
  ∀ u v, inner ℂ u (P v) = inner ℂ (P u) (P v)

private theorem Compress.mul {P Q : V →L[ℂ] V} (hp : Compress P) (hq : Compress Q)
    (comm : Commute P Q) : Compress (P*Q) := by
  intro u v
  have e (w : V) : P (Q w) = Q (P w) := DFunLike.congr_fun comm.eq w
  change inner ℂ u (P (Q v)) = inner ℂ (P (Q u)) (P (Q v))
  calc
    _ = inner ℂ (P u) (P (Q v)) := hp u (Q v)
    _ = inner ℂ (P u) (Q (P v)) := by rw [e]
    _ = inner ℂ (Q (P u)) (Q (P v)) := hq (P u) (P v)
    _ = _ := by rw [e, e]

private theorem Compress.diagonal {P : V →L[ℂ] V} (hp : Compress P) (u : V) :
    (inner ℂ u (P u)).re = ‖P u‖^2 := by
  rw [hp]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

variable (M : Binary.PVM k n V)

private theorem compress_single (i : Fin k) (x : Fin n) (b : Bool) :
    Compress (M.P i x b) := by
  intro u v
  rw [M.adjoint, M.idem]

private theorem compress_joint (x : Fin k → Fin n) (a : Fin k → Bool)
    (l : List (Fin k)) (hl : l.Nodup) :
    Compress ((l.map (fun i => M.P i (x i) (a i))).prod) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons]
    refine (compress_single M _ _ _).mul (ih hl) ?_
    apply Commute.list_prod_right
    intro T ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    have ne : i ≠ j := by rintro rfl; contradiction
    exact ContinuousLinearMap.ext (M.cross i j ne _ _ _ _)

/-- Mesure à effets positifs associée à des projections orthogonales. -/
def ofPVM : POVM k n V where
  ξ := M.ξ
  unit := M.unit
  P := M.P
  total := M.total
  adj := M.adjoint
  pos i x b u := by
    rw [(compress_single M i x b).diagonal]
    exact sq_nonneg _
  cross i j h x y b c := ContinuousLinearMap.ext (M.cross i j h x y b c)

theorem probability_ofPVM (x : Fin k → Fin n) (a : Fin k → Bool) :
    (ofPVM M).probability x a = ‖(ofPVM M).project x a M.ξ‖^2 :=
  (compress_joint M x a _ (List.nodup_finRange k)).diagonal _

variable (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

theorem pass_ofPVM (e : Fin m) :
    (ofPVM M).pass (fun i => q i e) (t e) = M.clause q t e := by
  unfold POVM.pass Binary.PVM.clause
  apply Finset.sum_congr rfl
  intro a _
  rw [probability_ofPVM]
  rfl

theorem win_ofPVM : (ofPVM M).win q t p = M.win q t p := by
  unfold POVM.win Binary.PVM.win
  apply Finset.sum_congr rfl
  intro e _
  rw [pass_ofPVM]

theorem subset : Binary.outcomes q t p ⊆ outcomes q t p := by
  rintro _ ⟨V, g, i, c, P, rfl⟩
  exact ⟨V, g, i, c, ofPVM P, win_ofPVM P q t p⟩

end
end XG.Effect

