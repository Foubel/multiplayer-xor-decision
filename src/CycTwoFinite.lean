import CycTwoCompression
import CycTwoDistributions

/-! Binary dilation with the isometric embedding kept explicit. The
finite-dimensional assertion is about the common commuting Hilbert space,
not a decomposition into tensor factors. -/
namespace XG.Cyclic.Two
noncomputable section
open Binary.Large
universe u v
variable {k n : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem dilation_compression [CompleteSpace V] (M : Model k n V) (h : M.Positive) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (N : Model k n W) (J : V →ₗᵢ[ℂ] W),
      N.Projective ∧ J M.ξ = N.ξ ∧ N.projectiveProb = M.effectProb ∧
      (∀ (l : List (Fin k)), l.Nodup → ∀ (x : Fin k → Fin n) (a : Fin k → Bool) (z y : V),
        inner ℂ (J z) ((l.map fun i => N.P i (x i) (a i)).prod (J y)) =
        inner ℂ z ((l.map fun i => M.P i (x i) (a i)).prod y)) ∧
      (FiniteDimensional ℂ V → FiniteDimensional ℂ W ∧
        Module.finrank ℂ W = 3^(k*n) * Module.finrank ℂ V) := by
  obtain ⟨W,_,_,_,N,J,hξ,hprob,hjoint,hfin⟩ := (positive M h).dilation_compression
  refine ⟨W,inferInstance,inferInstance,inferInstance,binary N.effects,J,
    binary_projective N,hξ,?_,?_,hfin⟩
  · funext x a
    rw [binary_projective_probability,hprob,positive_probability]
  · intro l hl x a z y
    have H := hjoint l hl x (answers k a) z y
    simp only [positive,answers_apply,Equiv.symm_apply_apply] at H
    exact H

theorem finite_dilation [FiniteDimensional ℂ V] (M : Model k n V) (h : M.Positive) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : FiniteDimensional ℂ W) (N : Model k n W), N.Projective ∧
      N.projectiveProb = M.effectProb ∧ Module.finrank ℂ W = 3^(k*n) * Module.finrank ℂ V := by
  obtain ⟨W,_,_,_,N,_,hN,_,hp,_,hfin⟩ := dilation_compression M h
  obtain ⟨hw,hd⟩ := hfin inferInstance
  exact ⟨W,inferInstance,inferInstance,hw,N,hN,hp,hd⟩

def finiteEffectTables (k n : ℕ) : Set (Prob k n) :=
  {f | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : FiniteDimensional ℂ V) (M : Model k n V), M.Positive ∧ M.effectProb = f}

def finiteProjectiveTables (k n : ℕ) : Set (Prob k n) :=
  {f | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : FiniteDimensional ℂ V) (M : Model k n V), M.Projective ∧ M.projectiveProb = f}

theorem finite_tables_eq (k n : ℕ) :
    finiteEffectTables.{u} k n = finiteProjectiveTables.{v} k n := by
  ext f
  constructor
  · rintro ⟨_,_,_,_,M,h,rfl⟩
    obtain ⟨_,_,_,_,N,hN,he,_⟩ := finite_dilation M h
    obtain ⟨W,_,_,_,P,J,hP⟩ := Model.resize.{u,v} N
    exact ⟨W,inferInstance,inferInstance,FiniteDimensional.of_injective J.toLinearMap J.injective,
      P,hP.projective hN,hP.projectiveProb.trans he⟩
  · rintro ⟨_,_,_,_,M,h,rfl⟩
    obtain ⟨W,_,_,_,N,J,hN⟩ := Model.resize.{v,u} M
    obtain ⟨hpos,he⟩ := projective_is_positive N (hN.projective h)
    exact ⟨W,inferInstance,inferInstance,FiniteDimensional.of_injective J.toLinearMap J.injective,
      N,hpos,he.trans hN.projectiveProb⟩

#print axioms dilation_compression
#print axioms finite_dilation
#print axioms finite_tables_eq
end
end XG.Cyclic.Two
