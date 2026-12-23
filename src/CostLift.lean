import CostLiftStep

/-!
Le relèvement est nul sur l'étage final. On descend jusqu'au premier
étage en autorisant successivement les coordonnées d'une base du réseau
de têtes. Aucun rang local ni global n'est supposé strictement positif.
-/

namespace XG.RatPoly
noncomputable section
open XG.Aug XG.FinDet RightDiff

namespace Lift

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (s : ℕ)

theorem descend (j : ℕ) (hj : 0 < j) (hs : j ≤ s)
    (h : Represents q t s (fun w => w ∈ stage q (j+1))) :
    Represents q t s (fun w => w ∈ stage q j) := by
  classical
  have := finite_layers q j
  have := free_layers q j
  let I := Module.Free.ChooseBasisIndex ℤ (Layers q j)
  let b := Module.Free.chooseBasis ℤ (Layers q j)
  have extend : ∀ S : Finset I, Represents q t s (face b S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨P,hP,hval⟩ := h
      exact ⟨P,hP,fun w hw => hval w (face_empty b hw)⟩
    | @insert i S _ ih => exact face_insert b hj hs i S ih
  obtain ⟨P,hP,hval⟩ := extend Finset.univ
  exact ⟨P,hP,fun w hw => hval w (face_univ b hw)⟩

theorem to_first (j : ℕ) (hj : j ≤ s)
    (h : Represents q t s (fun w => w ∈ stage q (j+1))) :
    Represents q t s (fun w => w ∈ stage q 1) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact ih (Nat.le_of_succ_le hj) (descend q t s (j+1) (Nat.succ_pos _) hj h)

theorem start (ht : Truncated q t (s+1)) :
    Represents q t s (fun w => w ∈ stage q (s+1)) := by
  refine ⟨0, vanZero _, ?_⟩
  intro w hw
  have h := ht w fun i => (delta_deep (Nat.succ_pos _)).mp ((mem_stage q _).mp hw i)
  refine ⟨0, by simp, ?_⟩
  rw [h, Int.cast_zero]
  rfl

end Lift

open Lift

/-- Une seule fonction de degré au plus s sur le produit des groupes
libres prend des valeurs entières sur les lectures de tous les mots et
relève leur score modulo deux. -/
theorem lift_sign {k m n : ℕ} (q : Table k m n) (t : Targets m) (s : ℕ)
    (ht : Truncated q t (s+1)) :
    ∃ P : (Fin k → FreeGroup (Fin n)) → ℚ, RightDiff.Van (s+1) P ∧
      ∀ w : FreeGroup (Fin m), ∃ z : ℤ,
        P (fun i => FreeGroup.map (q i) w) = (z : ℚ) ∧ (z : ZMod 2) = (score t w).toAdd := by
  obtain ⟨P,hP,hval⟩ := to_first q t s s le_rfl (start q t s ht)
  exact ⟨P,hP,fun w => hval w ((mem_stage q 1).mpr fun _ => diff_mem_fil _)⟩

end
end XG.RatPoly

