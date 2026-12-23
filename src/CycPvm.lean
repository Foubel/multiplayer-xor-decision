import CycPvmPerfect
import CycPvmPadding

/-! Interface for cyclic output projective games. The analytic implication
at the supremum and the tensor realization at a specified dimension have
no algebraic hypotheses. The final chain of equivalences is parameterized
by the separate implication from valid words to a tensor realization. -/
namespace XG.Cyclic
noncomputable section
universe u

variable {k m n r : ℕ} [NeZero r]
variable (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

namespace Factor

theorem outcomes_subset : outcomes q t p ⊆ XG.Cyclic.outcomes.{u} q t p := by
  rintro _ ⟨d,hd,M,rfl⟩
  rw [XG.Cyclic.outcomes_eq.{u,0}]
  exact ⟨Binary.Factor.Hilbert d,inferInstance,inferInstance,inferInstance,
    M.toPVM,(M.win_eq q t p).symm⟩

theorem attained_to_value (hp : Law p) (h : 1 ∈ outcomes q t p) : value q t p = 1 := by
  have H : ∀ z ∈ outcomes q t p, z ≤ 1 :=
    fun z hz => upper.{0} q t p hp z (outcomes_subset q t p hz)
  exact le_antisymm (csSup_le ⟨1,h⟩ H) (le_csSup ⟨1,H⟩ h)

theorem value_to_commuting (hp : Law p) (h : value q t p = 1) :
    commutingValue.{u} q t p = 1 := by
  have b : BddAbove (XG.Cyclic.outcomes.{u} q t p) := ⟨1,upper q t p hp⟩
  refine le_antisymm (Real.sSup_le (upper q t p hp) zero_le_one) ?_
  rw [← h]
  have ne : (Factor.outcomes q t p).Nonempty := by
    by_contra hn
    rw [value,Set.not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty] at h
    exact zero_ne_one h
  exact csSup_le ne (fun z hz => le_csSup b (outcomes_subset q t p hz))

theorem value_to_valid (hp : Law p) (h : value q t p = 1) : Valid q t :=
  XG.Cyclic.value_to_valid.{0} q t p hp (value_to_commuting q t p hp h)

end Factor

theorem projective_chain (hp : Law p) :
    (TensorPerfect q t ↔ Factor.Perfect q t) ∧
    (Factor.Perfect q t ↔ 1 ∈ Factor.outcomes q t p) ∧
    (1 ∈ Factor.outcomes q t p → Factor.value q t p = 1) ∧
    (Factor.value q t p = 1 → commutingValue.{u} q t p = 1) ∧
    (commutingValue.{u} q t p = 1 → Valid q t) :=
  ⟨Factor.tensor_iff q t,Factor.perfect_iff q t p hp,Factor.attained_to_value q t p hp,
    Factor.value_to_commuting q t p hp,value_to_valid q t p hp⟩

theorem Factor.certificate (hp : Law p) (realize : Valid q t → TensorPerfect q t) :
    (commutingValue.{u} q t p = 1 ↔ Factor.value q t p = 1) ∧
    (Factor.value q t p = 1 ↔ 1 ∈ Factor.outcomes q t p) ∧
    (1 ∈ Factor.outcomes q t p ↔ Factor.Perfect q t) ∧
    (Factor.Perfect q t ↔ Valid q t) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := projective_chain.{u} q t p hp
  have H := h₂.mp ∘ h₁.mp ∘ realize
  exact ⟨⟨h₃ ∘ H ∘ h₅,h₄⟩,⟨H ∘ h₅ ∘ h₄,h₃⟩,h₂.symm,
    ⟨h₅ ∘ h₄ ∘ h₃ ∘ h₂.mp,h₁.mp ∘ realize⟩⟩

#print axioms projective_chain
#print axioms Factor.certificate
end
end XG.Cyclic
