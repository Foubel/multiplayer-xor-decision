import CycTwoValue
import BWHDecision

/-! A word representing the central sign gives the same quantitative
bound on commuting POVMs as on commuting projective measurements. -/
namespace XG.BWH
noncomputable section
universe u

variable {k m n : ℕ} (q : Table k m n) (t : Targets m)

theorem gap_sharp {l : List (Fin m)} (hl : word q t l = sigma k n)
    (p : Fin m → ℝ) (hp : Law p) {μ : ℝ} (hμ : ∀ i, μ ≤ p i) :
    0 < l.length ∧
    Binary.Large.commutingValue.{u} q t p ≤ 1 - μ / (l.length : ℝ)^2 ∧
    Binary.Large.Effect.commutingValue.{u} q t p ≤ 1 - μ / (l.length : ℝ)^2 := by
  obtain ⟨hd,hb⟩ := Cyclic.Two.effect_refuted_gap.{u} q t p hp
    ((refuted_at_iff q t l.length).mpr ⟨l,rfl,(word_sigma q t l).mp hl⟩) hμ
  exact ⟨hd,(Cyclic.Two.effect_projective.{u,u} q t p).symm.trans_le hb,hb⟩

#print axioms gap_sharp
end
end XG.BWH
