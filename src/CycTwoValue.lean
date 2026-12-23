import CycTwoDistributions
import PvmLarge
import PvmLargeEffect

/-! The exact outcome sets agree. No normalization or sign condition on
the weights is needed for equality of scores defined by the Born rule. -/
namespace XG.Cyclic.Two
noncomputable section
universe u v
variable {k m n : ℕ} (q : Table k m n) (t : XG.Targets m) (p : Fin m → ℝ)

theorem projective_outcomes :
    Cyclic.outcomes.{u} q t p = Binary.Large.outcomes.{v} q t p := by
  rw [Cyclic.outcomes_eq.{u,v}]
  ext z
  constructor
  · rintro ⟨V,g,I,c,M,rfl⟩
    exact ⟨V,g,I,c,binary M.effects,binary_projective M,binary_projective_win q t p M⟩
  · rintro ⟨V,g,I,c,M,h,rfl⟩
    exact ⟨V,g,I,c,projective M h,projective_win q t p M h⟩

theorem positive_outcomes :
    POVM.outcomes.{u} q t p = Binary.Large.Effect.outcomes.{v} q t p := by
  rw [Binary.Large.Effect.independence.{v,u}]
  ext z
  constructor
  · rintro ⟨V,g,I,c,M,rfl⟩
    exact ⟨V,g,I,c,binary M,binary_positive M,binary_win q t p M⟩
  · rintro ⟨V,g,I,c,M,h,rfl⟩
    exact ⟨V,g,I,c,positive M h,positive_win q t p M h⟩

theorem projective_value :
    Cyclic.commutingValue.{u} q t p = Binary.Large.commutingValue.{v} q t p :=
  congrArg sSup (projective_outcomes q t p)

theorem positive_value :
    POVM.commutingValue.{u} q t p = Binary.Large.Effect.commutingValue.{v} q t p :=
  congrArg sSup (positive_outcomes q t p)

/-- The same real scores are attained by binary POVMs and PVMs, with
arbitrary universes on both sides. -/
theorem effect_projective_outcomes :
    Binary.Large.Effect.outcomes.{u} q t p = Binary.Large.outcomes.{v} q t p := by
  rw [← positive_outcomes.{u,u},POVM.outcomes_eq,projective_outcomes.{u,v}]

theorem effect_projective :
    Binary.Large.Effect.commutingValue.{u} q t p = Binary.Large.commutingValue.{v} q t p :=
  congrArg sSup (effect_projective_outcomes q t p)

theorem effect_projective_outcomes_small :
    XG.Effect.outcomes q t p = Binary.outcomes q t p := by
  rw [← Binary.Large.Effect.outcomes_eq.{0},← Binary.Large.outcomes_eq.{0},
    effect_projective_outcomes.{0,0}]

theorem effect_projective_small :
    XG.Effect.commutingValue q t p = Binary.commutingValue q t p :=
  congrArg sSup (effect_projective_outcomes_small q t p)

theorem effect_refuted_gap (hp : Law p) {d : ℕ} (h : Search.Refuted q t d)
    {μ : ℝ} (hμ : ∀ i, μ ≤ p i) :
    0 < d ∧ Binary.Large.Effect.commutingValue.{u} q t p ≤ 1 - μ / (d:ℝ)^2 := by
  rw [effect_projective.{u,0},Binary.Large.commutingValue_eq]
  exact Binary.refuted_gap q t p hp h hμ

#print axioms projective_outcomes
#print axioms positive_outcomes
#print axioms effect_projective_outcomes
#print axioms effect_projective
#print axioms effect_projective_small
#print axioms effect_refuted_gap
end
end XG.Cyclic.Two
