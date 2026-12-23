import CycTwoModel
import CycDilation

/-! Binary dilation preserves the entire table of probabilities. Neither
the game nor a law on clauses is needed. The output space can be taken
in any requested universe. -/
namespace XG.Cyclic.Two
noncomputable section
open Binary.Large
universe u v
variable {k n : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem projective_is_positive (M : Model k n V) (h : M.Projective) :
    M.Positive ∧ M.effectProb = M.projectiveProb := by
  constructor
  · have H := binary_positive (projective M h).effects
    rwa [binary_projective_inv] at H
  · have H := binary_probability (projective M h).effects
    rw [binary_projective_inv] at H
    funext x a
    exact (H x a).trans (projective_probability M h x a)

theorem dilation [CompleteSpace V] (M : Model k n V) (h : M.Positive) :
    ∃ (W : Type v) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (N : Model k n W), N.Projective ∧ N.projectiveProb = M.effectProb := by
  obtain ⟨W,_,_,_,N,hN⟩ := (positive M h).dilation
  obtain ⟨T,_,_,_,Q,_,hQ⟩ := Model.resize.{u,v} (binary N.effects)
  refine ⟨T,inferInstance,inferInstance,inferInstance,Q,hQ.projective (binary_projective N),?_⟩
  rw [hQ.projectiveProb]
  funext x a
  rw [binary_projective_probability,hN,positive_probability]

abbrev Prob (k n : ℕ) := (Fin k → Fin n) → (Fin k → Bool) → ℝ

def effectTables (k n : ℕ) : Set (Prob k n) :=
  {f | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : Model k n V), M.Positive ∧ M.effectProb = f}

def projectiveTables (k n : ℕ) : Set (Prob k n) :=
  {f | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : Model k n V), M.Projective ∧ M.projectiveProb = f}

theorem tables_eq (k n : ℕ) :
    effectTables.{u} k n = projectiveTables.{v} k n := by
  ext f
  constructor
  · rintro ⟨_,_,_,_,M,h,rfl⟩
    exact dilation M h
  · rintro ⟨_,_,_,_,M,h,rfl⟩
    obtain ⟨W,_,_,_,N,_,hN⟩ := Model.resize.{v,u} M
    obtain ⟨hpos,he⟩ := projective_is_positive N (hN.projective h)
    exact ⟨W,inferInstance,inferInstance,inferInstance,N,hpos,he.trans hN.projectiveProb⟩

#print axioms projective_is_positive
#print axioms dilation
#print axioms tables_eq
end
end XG.Cyclic.Two
