import PvmLargeModel
import PvmTensor

/-!
Les ensembles de scores associés aux mesures projectives sont indépendants
de l'univers du Hilbert ambiant. Énoncé final en termes de probabilités,
pour des dimensions locales de joueurs pouvant être toutes différentes.
-/
namespace XG.Binary.Large
noncomputable section
universe u v

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

def outcomes : Set ℝ :=
  {z | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : Model k n V), M.Projective ∧
      Model.score M.projectiveProb q t p = z}

def commutingValue := sSup (outcomes.{u} q t p)

theorem subset : outcomes.{u} q t p ⊆ outcomes.{v} q t p := by
  rintro _ ⟨V,g,I,c,M,hM,rfl⟩
  obtain ⟨W,g',I',c',N,f,h⟩ := Model.resize.{u,v} M
  refine ⟨W,g',I',c',N,h.projective hM,?_⟩
  rw [h.projectiveProb]

theorem independence : outcomes.{u} q t p = outcomes.{v} q t p :=
  Set.Subset.antisymm (subset _ _ _) (subset _ _ _)

theorem outcomes_eq : outcomes.{u} q t p = Binary.outcomes q t p := by
  rw [independence.{u,0}]
  ext z
  constructor
  · rintro ⟨V,g,I,c,M,hM,rfl⟩
    let P : PVM k n V := ⟨M.ξ,M.unit,M.P,M.total,hM.idem,hM.orth,M.cross⟩
    exact ⟨V,g,I,c,P,rfl⟩
  · rintro ⟨V,g,I,c,P,rfl⟩
    let M : Model k n V := ⟨P.ξ,P.unit,P.P,P.total,P.cross⟩
    exact ⟨V,g,I,c,M,⟨P.idem,P.orth⟩,rfl⟩

theorem commutingValue_eq : commutingValue.{u} q t p = Binary.commutingValue q t p :=
  congrArg sSup (outcomes_eq q t p)

theorem certificate (hp : Law p) :
    (decideXor q t = true ↔ commutingValue.{u} q t p = 1) ∧
    (commutingValue.{u} q t p = 1 ↔ 1 ∈ outcomes.{u} q t p) ∧
    (commutingValue.{u} q t p = 1 ↔ Factor.value q t p = 1) ∧
    (Factor.value q t p = 1 ↔ 1 ∈ Factor.outcomes q t p) ∧
    (1 ∈ Factor.outcomes q t p ↔ Factor.Perfect q t) := by
  rw [commutingValue_eq,outcomes_eq]
  exact ⟨(Factor.certificate q t p hp).1,(Binary.attained_iff q t p hp).symm,
    (Factor.certificate q t p hp).2⟩

theorem negative_gap (h : decideXor q t = false) :
    ∃ d : ℕ, Search.Refuted q t d ∧ ∀ (p : Fin m → ℝ), Law p →
      ∀ μ : ℝ, 0 < μ → (∀ i, μ ≤ p i) →
        Factor.value q t p ≤ commutingValue.{u} q t p ∧
        commutingValue.{u} q t p ≤ 1 - μ / (d:ℝ)^2 ∧ 1 - μ / (d:ℝ)^2 < 1 := by
  simp only [Factor.value_eq,commutingValue_eq]
  exact Binary.negative_gap q t h

#print axioms XG.Binary.Large.outcomes_eq
#print axioms XG.Binary.Large.certificate
#print axioms XG.Binary.Large.negative_gap
end
end XG.Binary.Large
