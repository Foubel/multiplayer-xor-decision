import PvmLarge
import WireMain

/-!
Le calcul unique sur les codes naturels s'applique sans paramètre de
dimension ou d'univers. Il ne consulte pas les poids. Une réponse
négative donne un écart uniforme dès qu'un minorant des poids est fixé.
-/
namespace XG.Binary.Large
universe u

theorem uniform_decision :
    Computable Wire.decideCode ∧
    ∀ {k m n} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ), Law p →
      (Wire.decideCode (Wire.encodeGame q t) = true ↔ commutingValue.{u} q t p = 1) ∧
      (Wire.decideCode (Wire.encodeGame q t) = true ↔ Factor.value q t p = 1) ∧
      (Wire.decideCode (Wire.encodeGame q t) = true ↔ Factor.Perfect q t) := by
  refine ⟨Wire.computable_code,?_⟩
  intro k m n q t p hp
  rw [Wire.code_eq]
  obtain ⟨a,_,b,c,d⟩ := certificate.{u} q t p hp
  exact ⟨a,a.trans b,a.trans (b.trans (c.trans d))⟩

theorem encoded_gap {k m n : ℕ} (q : Table k m n) (t : Targets m)
    (h : Wire.decideCode (Wire.encodeGame q t) = false) :
    ∃ d : ℕ, Search.Refuted q t d ∧ ∀ (p : Fin m → ℝ), Law p →
      ∀ μ : ℝ, 0 < μ → (∀ i, μ ≤ p i) →
        Factor.value q t p ≤ commutingValue.{u} q t p ∧
        commutingValue.{u} q t p ≤ 1 - μ / (d:ℝ)^2 ∧ 1 - μ / (d:ℝ)^2 < 1 := by
  rw [Wire.code_eq] at h
  exact negative_gap q t h

#print axioms XG.Binary.Large.uniform_decision
#print axioms XG.Binary.Large.encoded_gap
end XG.Binary.Large
