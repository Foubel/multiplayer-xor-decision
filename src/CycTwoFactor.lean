import CycTwoBase
import CycPvmFactors
import PvmTensor

/-! Exact conversion of finite tensor strategies with one matrix per local
question and outcome. Each individual player's dimension is preserved. -/
namespace XG.Cyclic.Two
noncomputable section

variable {k m n D : ℕ} {d : Fin k → ℕ}

private theorem meas_ext {A B : Binary.Factor.Measurement D} (h : A.P = B.P) : A = B := by
  cases A
  cases B
  cases h
  rfl

private theorem meas2_ext {A B : Factor.Measurement D 2} (h : A.P = B.P) : A = B := by
  cases A
  cases B
  cases h
  rfl

def measurement (D : ℕ) : Binary.Factor.Measurement D ≃ Factor.Measurement D 2 where
  toFun M := {
    P a := M.P (bit.symm a)
    total := by rw [sum_two,Equiv.symm_apply_apply,Equiv.symm_apply_apply,M.total]
    pair := pair_of_idem M.P M.total M.idem
    adj _ := M.adj _ }
  invFun M := {
    P a := M.P (bit a)
    total := (sum_two _).symm.trans M.total
    idem a := by rw [M.pair,ite_eq_left rfl]
    adj _ := M.adj _ }
  left_inv M := meas_ext (funext fun b => congrArg M.P (bit.symm_apply_apply b))
  right_inv M := meas2_ext (funext fun a => congrArg M.P (bit.apply_symm_apply a))

private theorem strategy_ext {A B : Binary.Factor.Strategy k n d}
    (h : A.ξ = B.ξ) (p : A.measure = B.measure) : A = B := by
  cases A
  cases B
  cases h
  cases p
  rfl

private theorem strategy2_ext {A B : Factor.Strategy k n 2 d}
    (h : A.ξ = B.ξ) (p : A.measure = B.measure) : A = B := by
  cases A
  cases B
  cases h
  cases p
  rfl

def strategy (n : ℕ) (d : Fin k → ℕ) :
    Binary.Factor.Strategy k n d ≃ Factor.Strategy k n 2 d where
  toFun M := ⟨M.ξ,M.unit,fun i x => measurement (d i) (M.measure i x)⟩
  invFun M := ⟨M.ξ,M.unit,fun i x => (measurement (d i)).symm (M.measure i x)⟩
  left_inv M := by
    refine strategy_ext rfl ?_
    exact funext fun i => funext fun x => (measurement (d i)).symm_apply_apply (M.measure i x)
  right_inv M := by
    refine strategy2_ext rfl ?_
    exact funext fun i => funext fun x => (measurement (d i)).apply_symm_apply (M.measure i x)

variable (q : Table k m n) (t : XG.Targets m) (p : Fin m → ℝ)

theorem strategy_probability (S : Binary.Factor.Strategy k n d) (e : Fin m)
    (a : Fin k → Bool) : (strategy n d S).probability q e (answers k a) =
      S.probability q e a := by
  simp only [Factor.Strategy.probability,Binary.Factor.Strategy.probability,
    answers_apply,strategy,measurement,Equiv.coe_fn_mk,Equiv.symm_apply_apply]

theorem strategy_clause (S : Binary.Factor.Strategy k n d) (e : Fin m) :
    (strategy n d S).clause q t e = S.clause q t e :=
  clause (strategy_probability q S e) (t e)

theorem strategy_win (S : Binary.Factor.Strategy k n d) :
    (strategy n d S).win q t p = S.win q t p := by
  simp only [Factor.Strategy.win,Binary.Factor.Strategy.win,strategy_clause]

theorem factor_outcomes :
    Factor.outcomes q t p = Binary.Factor.outcomes q t p := by
  ext z
  constructor
  · rintro ⟨d,h,M,rfl⟩
    obtain ⟨S,rfl⟩ := (strategy n d).surjective M
    exact ⟨d,h,S,(strategy_win q t p S).symm⟩
  · rintro ⟨d,h,S,rfl⟩
    exact ⟨d,h,strategy n d S,strategy_win q t p S⟩

theorem factor_value :
    Factor.value q t p = Binary.Factor.value q t p :=
  congrArg sSup (factor_outcomes q t p)

theorem tensor_outcomes :
    Factor.outcomes q t p = Binary.tensorOutcomes q t p :=
  (factor_outcomes q t p).trans (Binary.Factor.outcomes_eq q t p)

theorem tensor_value :
    Factor.value q t p = Binary.tensorValue q t p :=
  congrArg sSup (tensor_outcomes q t p)

theorem factor_perfect :
    Factor.Perfect q t ↔ Binary.Factor.Perfect q t := by
  constructor
  · rintro ⟨d,h,M,H⟩
    obtain ⟨S,rfl⟩ := (strategy n d).surjective M
    exact ⟨d,h,S,fun e => (strategy_clause q t S e).symm.trans (H e)⟩
  · rintro ⟨d,h,S,H⟩
    exact ⟨d,h,strategy n d S,fun e => (strategy_clause q t S e).trans (H e)⟩

#print axioms strategy
#print axioms strategy_probability
#print axioms factor_outcomes
#print axioms factor_perfect
#print axioms tensor_value
end
end XG.Cyclic.Two
