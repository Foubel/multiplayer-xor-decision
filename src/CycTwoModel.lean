import CycTwoBase

/-! Equivalences on each fixed space and equality of the probability of
every response for every question tuple, including tuples outside the game. -/
namespace XG.Cyclic.Two
noncomputable section
open Binary.Large

variable {k m n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem model_ext {M N : Model k n V} (h : M.ξ = N.ξ) (p : M.P = N.P) : M = N := by
  cases M
  cases N
  cases h
  cases p
  rfl

theorem binary_positive_inv (M : Model k n V) (h : M.Positive) :
    binary (positive M h) = M := by
  refine model_ext rfl ?_
  funext i x b
  exact congrArg (M.P i x) (bit.symm_apply_apply b)

theorem binary_projective_inv (M : Model k n V) (h : M.Projective) :
    binary (projective M h).effects = M := by
  refine model_ext rfl ?_
  funext i x b
  exact congrArg (M.P i x) (bit.symm_apply_apply b)

private theorem povm_ext {M N : POVM k n 2 V} (h : M.ξ = N.ξ) (p : M.P = N.P) :
    M = N := by
  cases M
  cases N
  cases h
  cases p
  rfl

theorem positive_binary (M : POVM k n 2 V) :
    positive (binary M) (binary_positive M) = M := by
  refine povm_ext rfl ?_
  funext i x a
  exact congrArg (M.P i x) (bit.apply_symm_apply a)

theorem projective_binary (M : PVM k n 2 V) :
    projective (binary M.effects) (binary_projective M) = M := by
  refine PVM.ext rfl ?_
  funext i x a
  exact congrArg (M.P i x) (bit.apply_symm_apply a)

def positiveEquiv : {M : Model k n V // M.Positive} ≃ POVM k n 2 V where
  toFun M := positive M.1 M.2
  invFun M := ⟨binary M,binary_positive M⟩
  left_inv M := Subtype.ext (binary_positive_inv M.1 M.2)
  right_inv := positive_binary

def projectiveEquiv : {M : Model k n V // M.Projective} ≃ PVM k n 2 V where
  toFun M := projective M.1 M.2
  invFun M := ⟨binary M.effects,binary_projective M⟩
  left_inv M := Subtype.ext (binary_projective_inv M.1 M.2)
  right_inv := projective_binary

theorem binary_probability (M : POVM k n 2 V) (x : Fin k → Fin n) (a : Fin k → Bool) :
    (binary M).effectProb x a = M.probability x (answers k a) := rfl

theorem binary_projective_probability (M : PVM k n 2 V) (x : Fin k → Fin n)
    (a : Fin k → Bool) :
    (binary M.effects).projectiveProb x a = M.effects.probability x (answers k a) := by
  rw [M.effects_probability (m := 1) (fun i _ => x i) 0]
  rfl

theorem positive_probability (M : Model k n V) (h : M.Positive)
    (x : Fin k → Fin n) (a : Fin k → Bool) :
    (positive M h).probability x (answers k a) = M.effectProb x a := by
  rw [← binary_probability,binary_positive_inv]

theorem projective_probability (M : Model k n V) (h : M.Projective)
    (x : Fin k → Fin n) (a : Fin k → Bool) :
    (projective M h).effects.probability x (answers k a) = M.projectiveProb x a := by
  rw [← binary_projective_probability,binary_projective_inv]

variable (q : Table k m n) (t : XG.Targets m) (p : Fin m → ℝ)

theorem binary_win (M : POVM k n 2 V) :
    Model.score (binary M).effectProb q t p = M.win q t p := by
  unfold Model.score POVM.win POVM.pass
  apply Finset.sum_congr rfl
  intro e _
  exact congrArg (p e * ·) (clause (fun a =>
    (binary_probability M (fun i => q i e) a).symm) (t e)).symm

theorem binary_projective_win (M : PVM k n 2 V) :
    Model.score (binary M.effects).projectiveProb q t p = M.win q t p := by
  rw [← M.effects_win,← binary_win]
  have he : (binary M.effects).projectiveProb = (binary M.effects).effectProb := by
    funext x a
    exact binary_projective_probability M x a
  rw [he]

theorem positive_win (M : Model k n V) (h : M.Positive) :
    (positive M h).win q t p = Model.score M.effectProb q t p := by
  rw [← binary_win,binary_positive_inv]

theorem projective_win (M : Model k n V) (h : M.Projective) :
    (projective M h).win q t p = Model.score M.projectiveProb q t p := by
  rw [← binary_projective_win,binary_projective_inv]

#print axioms positiveEquiv
#print axioms projectiveEquiv
#print axioms positive_win
#print axioms projective_win
end
end XG.Cyclic.Two
