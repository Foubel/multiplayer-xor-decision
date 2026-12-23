import EffectGap
import PvmLarge
import PvmLargeEffect
import WireMain

/-! No dilation or attainment assumption is used in the necessity proof.
The sufficient strategy already uses binary projections. -/
namespace XG.Effect
noncomputable section
universe u

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

theorem negative_gap (h : decideXor q t = false) :
    ∃ d : ℕ, Search.Refuted q t d ∧ ∀ (p : Fin m → ℝ), Law p →
      ∀ μ : ℝ, 0 < μ → (∀ i, μ ≤ p i) →
        commutingValue q t p ≤ 1 - μ / coefficient k d ^ 2 ∧
        1 - μ / coefficient k d ^ 2 < 1 := by
  obtain ⟨d,hd,_⟩ := Binary.negative_gap q t h
  refine ⟨d,hd,fun p hp μ hm hμ => ⟨refuted_gap q t p hp hd hμ,?_⟩⟩
  have hh := (Binary.refuted_gap q t p hp hd hμ).1
  apply sub_lt_self
  unfold coefficient
  positivity

theorem decision (hp : Law p) :
    decideXor q t = true ↔ commutingValue q t p = 1 := by
  constructor
  · intro hx
    have h₁ := (Binary.decision q t p hp).1.mp hx
    have h₂ := (Binary.attained_iff q t p hp).mpr h₁
    exact le_antisymm (csSup_le (nonempty _ _ _) (bounded q t p hp))
      (le_csSup ⟨1,bounded q t p hp⟩ (subset q t p h₂))
  · intro hx
    by_contra hn
    obtain ⟨_,_,hd⟩ := negative_gap q t (Bool.eq_false_iff.mpr hn)
    have : Nonempty (Fin m) := by
      by_contra he
      have : IsEmpty (Fin m) := not_nonempty_iff.mp he
      simpa using hp.2
    obtain ⟨e,_,he⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
    obtain ⟨h₁,h₂⟩ := hd p hp (p e) (hp.1 _) (fun i => he i (Finset.mem_univ _))
    exact (ne_of_lt (lt_of_le_of_lt h₁ h₂)) hx

theorem attained (hp : Law p) :
    commutingValue q t p = 1 ↔ 1 ∈ outcomes q t p := by
  constructor
  · intro h
    exact subset q t p ((Binary.attained_iff q t p hp).mpr
      ((Binary.decision q t p hp).1.mp ((decision q t p hp).mpr h)))
  · intro h
    exact le_antisymm (csSup_le (nonempty _ _ _) (bounded q t p hp))
      (le_csSup ⟨1,bounded q t p hp⟩ h)

/-- The general commuting model here permits arbitrary positive binary
effects on a Hilbert space in universe u. The tensor strategy is given
by ordinary finite local projectors, with player-dependent dimensions. -/
theorem certificate (hp : Law p) :
    (Wire.decideCode (Wire.encodeGame q t) = true ↔
      Binary.Large.Effect.commutingValue.{u} q t p = 1) ∧
    (Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
      1 ∈ Binary.Large.Effect.outcomes.{u} q t p) ∧
    (Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
      Binary.Large.commutingValue.{u} q t p = 1) ∧
    (Binary.Large.commutingValue.{u} q t p = 1 ↔ Binary.Factor.Perfect q t) := by
  rw [Wire.code_eq,Binary.Large.Effect.commutingValue_eq,
    Binary.Large.Effect.outcomes_eq,Binary.Large.commutingValue_eq]
  exact ⟨decision q t p hp,attained q t p hp,
    (decision q t p hp).symm.trans (Binary.decision q t p hp).1,
    (Binary.threshold q t p hp).trans (Binary.Factor.perfect_eq q t p hp).symm⟩

#print axioms certificate
#print axioms negative_gap
end
end XG.Effect
