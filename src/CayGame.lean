import CayClassification
import MainResults

/-! Game-theoretic interpretation of the unrestricted Cayley criterion.
We allow any full-support law, including the uniform law. -/
namespace XG.Cayley
noncomputable section
universe u
variable (G : Type) [Group G] [Fintype G]

abbrev count (G : Type) [Fintype G] := Fintype.card (Bool × G)

def game : Table (Fintype.card G) (count G) (Fintype.card G) :=
  fun i j => Fintype.equivFin G (questions ((Fintype.equivFin G).symm i)
    ((Fintype.equivFin (Bool × G)).symm j))

def goal : Targets (count G) :=
  fun i => target ((Fintype.equivFin (Bool × G)).symm i)

theorem correspond :
    Valid (game G) (goal G) ↔ ¬TrueRefutation G := by
  let e := Fintype.equivFin G
  let f := Fintype.equivFin (Bool × G)
  have he (w : FreeGroup (Bool × G)) :
      exactWord (game G) (FreeGroup.map f w) ↔ ∀ a : G, FreeGroup.map (questions a) w = 1 := by
    have hh (i : Fin (Fintype.card G)) :
        FreeGroup.map (game G i) (FreeGroup.map f w) =
        FreeGroup.map e (FreeGroup.map (questions (e.symm i)) w) := by
      rw [FreeGroup.map.comp,FreeGroup.map.comp]
      simp only [Function.comp_def,game,f,e,Equiv.symm_apply_apply]
    constructor
    · intro h a
      have hh' := (hh (e a)).symm.trans (h (e a))
      have ht := congrArg (FreeGroup.map e.symm) hh'
      rw [FreeGroup.map.comp,map_one,Equiv.symm_comp_self,FreeGroup.map.id,
          Equiv.symm_apply_apply] at ht
      exact ht
    · intro h i
      rw [hh,h,map_one]
  have hf : (score (goal G)).comp (FreeGroup.map f) = sign (G := G) := by
    apply FreeGroup.ext_hom
    intro x
    simp [score,goal,f]
  have hs (w) : score (goal G) (FreeGroup.map f w) = sign w :=
    DFunLike.congr_fun hf w
  rw [true_iff]
  constructor
  · rintro h ⟨w,hw,hu⟩
    exact hu ((hs w).symm.trans (h _ ((he w).mpr hw)))
  · intro h v hv
    let w := FreeGroup.map f.symm v
    have e' : FreeGroup.map f w = v := by
      rw [show w = FreeGroup.map f.symm v from rfl, FreeGroup.map.comp,Equiv.self_comp_symm,
        FreeGroup.map.id]
    by_contra hu
    exact h ⟨w,(he w).mp (e'.symm ▸ hv),fun h1 => hu (by rw [← e',hs,h1])⟩

theorem decide_cayley :
    Wire.decideCode (Wire.encodeGame (game G) (goal G)) = true ↔
      (∀ P : Sylow 2 G, ¬IsCyclic P) := by
  have hh := Wire.raw_valid (game G) (goal G)
  rw [Wire.decideRaw,Wire.solve_pack,correspond,(classification G).1,CyclicTwo] at hh
  rw [Wire.code_eq,hh,not_exists]

theorem quantum (p : Fin (count G) → ℝ) (hp : Law p) :
    (Binary.Large.Effect.commutingValue.{u} (game G) (goal G) p = 1 ↔
      ∀ P : Sylow 2 G, ¬IsCyclic P) ∧
    (Binary.Factor.Perfect (game G) (goal G) ↔ ∀ P : Sylow 2 G, ¬IsCyclic P) := by
  obtain ⟨hc,_,he,hf⟩ := Effect.certificate.{u} (game G) (goal G) p hp
  have h := hc.symm.trans (decide_cayley G)
  exact ⟨h, (he.trans hf).symm.trans h⟩

#print axioms decide_cayley
#print axioms quantum
end
end XG.Cayley
