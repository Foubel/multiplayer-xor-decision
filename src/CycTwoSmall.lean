import CycTwoValue

/-! The original Type-valued definitions in PvmBorn and EffectDef have
the same conversion as the universe-polymorphic model. -/
namespace XG.Cyclic.Two
noncomputable section
open Binary.Large

variable {k m n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def projectiveModel : Binary.PVM k n V ≃ {M : Model k n V // M.Projective} where
  toFun M := ⟨⟨M.ξ,M.unit,M.P,M.total,M.cross⟩,⟨M.idem,M.orth⟩⟩
  invFun M := ⟨M.val.ξ,M.val.unit,M.val.P,M.val.total,M.property.idem,
    M.property.orth,M.val.cross⟩
  left_inv _ := rfl
  right_inv _ := rfl

def positiveModel : XG.Effect.POVM k n V ≃ {M : Model k n V // M.Positive} where
  toFun M := ⟨⟨M.ξ,M.unit,M.P,M.total,fun i j h x y b c u =>
    DFunLike.congr_fun (M.cross i j h x y b c).eq u⟩,⟨M.adj,M.pos⟩⟩
  invFun M := ⟨M.val.ξ,M.val.unit,M.val.P,M.val.total,M.property.adj,M.property.pos,
    fun i j h x y b c => ContinuousLinearMap.ext (M.val.cross i j h x y b c)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def pvm : Binary.PVM k n V ≃ PVM k n 2 V := projectiveModel.trans projectiveEquiv

def povm : XG.Effect.POVM k n V ≃ POVM k n 2 V := positiveModel.trans positiveEquiv

theorem povm_probability (M : XG.Effect.POVM k n V)
    (x : Fin k → Fin n) (a : Fin k → Bool) :
    (povm M).probability x (answers k a) = M.probability x a :=
  positive_probability _ (positiveModel M).property x a

variable (q : Table k m n) (t : XG.Targets m) (p : Fin m → ℝ)

theorem pvm_probability (M : Binary.PVM k n V) (e : Fin m) (a : Fin k → Bool) :
    (pvm M).probability q e (answers k a) = M.probability q e a := by
  rw [← (pvm M).effects_probability]
  exact projective_probability _ (projectiveModel M).property (fun i => q i e) a

theorem pvm_clause (M : Binary.PVM k n V) (e : Fin m) :
    (pvm M).clause q t e = M.clause q t e :=
  clause (pvm_probability q M e) (t e)

theorem pvm_win (M : Binary.PVM k n V) : (pvm M).win q t p = M.win q t p :=
  projective_win q t p _ (projectiveModel M).property

theorem povm_pass (M : XG.Effect.POVM k n V) (x : Fin k → Fin n) (z : ZMod 2) :
    (povm M).pass x z = M.pass x z :=
  clause (povm_probability M x) z

theorem povm_win (M : XG.Effect.POVM k n V) : (povm M).win q t p = M.win q t p :=
  positive_win q t p _ (positiveModel M).property

theorem small_dilation [CompleteSpace V] (M : XG.Effect.POVM k n V) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (N : Binary.PVM k n W), ∀ {m : ℕ} (q : Table k m n) e a,
      N.probability q e a = M.probability (fun i => q i e) a := by
  obtain ⟨W,_,_,_,N,hN⟩ := (povm M).dilation
  obtain ⟨B,hB⟩ := pvm.surjective N
  refine ⟨W,inferInstance,inferInstance,inferInstance,B,?_⟩
  intro m q e a
  rw [← pvm_probability,← (pvm B).effects_probability,hB,hN,povm_probability]

#print axioms pvm_probability
#print axioms povm_probability
#print axioms pvm_win
#print axioms povm_win
#print axioms small_dilation
end
end XG.Cyclic.Two
