import CycTwoDistributions

/-! The four commuting models realize the same conditional distributions,
after the canonical change of the answer alphabet. Projective probabilities
are written as squared norms, positive probabilities as vector coefficients. -/
namespace XG.Cyclic.Two
noncomputable section
open Binary.Large
universe u v

abbrev CyclicProb (k n : ℕ) := (Fin k → Fin n) → (Fin k → ZMod 2) → ℝ

/-- Only the answer labels change. The question tuple is untouched. -/
def relabel (k n : ℕ) : CyclicProb k n ≃ Prob k n where
  toFun f x a := f x (answers k a)
  invFun f x a := f x ((answers k).symm a)
  left_inv f := funext fun x => funext fun a => congrArg (f x) ((answers k).apply_symm_apply a)
  right_inv f := funext fun x => funext fun a => congrArg (f x) ((answers k).symm_apply_apply a)

def cyclicEffectTables (k n : ℕ) : Set (CyclicProb k n) :=
  {f | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : POVM k n 2 V), M.probability = f}

def cyclicProjectiveTables (k n : ℕ) : Set (CyclicProb k n) :=
  {f | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : PVM k n 2 V), (fun x a => ‖M.project x id a M.ξ‖^2) = f}

variable {k n : ℕ}

section FixedSpace
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- At fixed state and fixed space no completeness or change of dimension
is needed for the dictionary between the alphabets. -/
theorem effect_on_space (ξ : V) (f : CyclicProb k n) :
    (∃ M : POVM k n 2 V, M.ξ = ξ ∧ M.probability = f) ↔
      ∃ M : Model k n V, M.Positive ∧ M.ξ = ξ ∧ M.effectProb = relabel k n f := by
  constructor
  · rintro ⟨M,h,rfl⟩
    exact ⟨binary M,binary_positive M,h,rfl⟩
  · rintro ⟨M,h,hξ,he⟩
    refine ⟨positive M h,hξ,(relabel k n).injective ?_⟩
    exact (congrArg Model.effectProb (binary_positive_inv M h)).trans he

theorem projective_on_space (ξ : V) (f : CyclicProb k n) :
    (∃ M : PVM k n 2 V, M.ξ = ξ ∧ (fun x a => ‖M.project x id a M.ξ‖^2) = f) ↔
      ∃ M : Model k n V, M.Projective ∧ M.ξ = ξ ∧ M.projectiveProb = relabel k n f := by
  constructor
  · rintro ⟨M,h,rfl⟩
    exact ⟨binary M.effects,binary_projective M,h,rfl⟩
  · rintro ⟨M,h,hξ,he⟩
    refine ⟨projective M h,hξ,(relabel k n).injective ?_⟩
    exact (congrArg Model.projectiveProb (binary_projective_inv M h)).trans he

end FixedSpace

theorem effect_table (f : CyclicProb k n) :
    f ∈ cyclicEffectTables.{u} k n ↔ relabel k n f ∈ effectTables.{v} k n := by
  constructor
  · rintro ⟨_,_,_,_,M,rfl⟩
    obtain ⟨W,_,_,_,N,_,hN⟩ := Model.resize.{u,v} (binary M)
    exact ⟨W,inferInstance,inferInstance,inferInstance,N,hN.positive (binary_positive M),
      hN.effectProb⟩
  · rintro ⟨_,_,_,_,N,h,he⟩
    obtain ⟨W,_,_,_,M,_,hM⟩ := Model.resize.{v,u} N
    obtain ⟨P,_,hP⟩ := (effect_on_space M.ξ f).mpr
      ⟨M,hM.positive h,rfl,hM.effectProb.trans he⟩
    exact ⟨W,inferInstance,inferInstance,inferInstance,P,hP⟩

theorem projective_table (f : CyclicProb k n) :
    f ∈ cyclicProjectiveTables.{u} k n ↔ relabel k n f ∈ projectiveTables.{v} k n := by
  constructor
  · rintro ⟨_,_,_,_,M,rfl⟩
    obtain ⟨W,_,_,_,N,_,hN⟩ := Model.resize.{u,v} (binary M.effects)
    exact ⟨W,inferInstance,inferInstance,inferInstance,N,hN.projective (binary_projective M),
      hN.projectiveProb⟩
  · rintro ⟨_,_,_,_,N,h,he⟩
    obtain ⟨W,_,_,_,M,_,hM⟩ := Model.resize.{v,u} N
    obtain ⟨P,_,hP⟩ := (projective_on_space M.ξ f).mpr
      ⟨M,hM.projective h,rfl,hM.projectiveProb.trans he⟩
    exact ⟨W,inferInstance,inferInstance,inferInstance,P,hP⟩

theorem cyclic_tables_eq (k n : ℕ) :
    cyclicEffectTables.{u} k n = cyclicProjectiveTables.{v} k n := by
  ext f
  rw [effect_table.{u,0},projective_table.{v,0},tables_eq.{0,0}]

/-- Every realization is one strategy for all questions and answers. -/
theorem joint_laws (f : CyclicProb k n) :
    (f ∈ cyclicEffectTables.{u} k n ↔ f ∈ cyclicProjectiveTables.{v} k n) ∧
    (f ∈ cyclicProjectiveTables.{v} k n ↔ relabel k n f ∈ projectiveTables.{u} k n) ∧
    (relabel k n f ∈ projectiveTables.{u} k n ↔ relabel k n f ∈ effectTables.{v} k n) :=
  ⟨by rw [cyclic_tables_eq.{u,v}], projective_table f, by rw [tables_eq.{v,u}]⟩

#print axioms effect_on_space
#print axioms projective_on_space
#print axioms effect_table
#print axioms projective_table
#print axioms cyclic_tables_eq
#print axioms joint_laws
end
end XG.Cyclic.Two
