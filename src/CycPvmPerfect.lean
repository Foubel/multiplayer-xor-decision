import CycPvmNecessary
import CycPvmLocal

/-! A perfect local realization gives score one for an actual commuting PVM.
The converse at the supremum gives the free-word criterion. -/
namespace XG.Cyclic
noncomputable section
universe u

variable {k m n r : ℕ} [NeZero r]
variable (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

theorem tensor_to_outcomes (hp : Law p) (h : TensorPerfect q t) :
    1 ∈ outcomes.{u} q t p := by
  obtain ⟨d,_,M,_,hM⟩ := (tensor_iff q t).mp h
  rw [outcomes_eq.{u,0}]
  exact ⟨Space k d,inferInstance,inferInstance,inferInstance,M,(M.win_iff q t p hp).mpr hM⟩

theorem attained_to_value (hp : Law p) (h : 1 ∈ outcomes.{u} q t p) :
    commutingValue.{u} q t p = 1 :=
  le_antisymm (csSup_le ⟨1,h⟩ (upper q t p hp)) (le_csSup ⟨1,upper q t p hp⟩ h)

theorem tensor_to_value (hp : Law p) (h : TensorPerfect q t) :
    commutingValue.{u} q t p = 1 :=
  attained_to_value q t p hp (tensor_to_outcomes q t p hp h)

#print axioms tensor_to_outcomes
#print axioms tensor_to_value
end
end XG.Cyclic
