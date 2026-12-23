import PvmLargeModel
import EffectDef

/-! Même transport de l'espace cyclique pour les mesures positives.
Les valeurs coïncident avec la définition de EffectDef pour toute loi,
indépendamment du passage des effets aux involutions. -/
namespace XG.Binary.Large.Effect
noncomputable section
universe u v

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

def outcomes : Set ℝ :=
  {z | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : Model k n V), M.Positive ∧
      Model.score M.effectProb q t p = z}

def commutingValue := sSup (outcomes.{u} q t p)

theorem subset : outcomes.{u} q t p ⊆ outcomes.{v} q t p := by
  rintro _ ⟨V,g,I,c,M,hM,rfl⟩
  obtain ⟨W,g',I',c',N,f,h⟩ := Model.resize.{u,v} M
  refine ⟨W,g',I',c',N,h.positive hM,?_⟩
  rw [h.effectProb]

theorem independence : outcomes.{u} q t p = outcomes.{v} q t p :=
  Set.Subset.antisymm (subset _ _ _) (subset _ _ _)

theorem outcomes_eq : outcomes.{u} q t p = XG.Effect.outcomes q t p := by
  rw [independence.{u,0}]
  ext z
  constructor
  · rintro ⟨V,g,I,c,M,hM,rfl⟩
    let P : XG.Effect.POVM k n V := {
      ξ := M.ξ
      unit := M.unit
      P := M.P
      total := M.total
      adj := hM.adj
      pos := hM.pos
      cross := fun i j h x y b c => ContinuousLinearMap.ext (M.cross i j h x y b c) }
    exact ⟨V,g,I,c,P,rfl⟩
  · rintro ⟨V,g,I,c,P,rfl⟩
    let M : Model k n V := {
      ξ := P.ξ
      unit := P.unit
      P := P.P
      total := P.total
      cross := fun i j h x y b c u => DFunLike.congr_fun (P.cross i j h x y b c).eq u }
    exact ⟨V,g,I,c,M,⟨P.adj,P.pos⟩,rfl⟩

theorem commutingValue_eq : commutingValue.{u} q t p = XG.Effect.commutingValue q t p :=
  congrArg sSup (outcomes_eq q t p)

#print axioms XG.Binary.Large.Effect.outcomes_eq
#print axioms XG.Binary.Large.Effect.commutingValue_eq
end
end XG.Binary.Large.Effect
