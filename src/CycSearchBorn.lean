import CycSearchMatrix

/-! Exact Born probabilities as finite sums of integral multiples of
roots of unity, divided by a positive integer. No numerical evaluation
is required to construct this symbolic representation. -/
namespace XG.Cyclic.Code

variable (a : Raw) (w : Model) [NeZero (modulus a)]

def component (j : Fin a.2.1) (u : Fin a.1 → ZMod (modulus a)) (x : BasisIdx a.1 w.1) :
    Phase (modulus a) :=
  ∑ y : BasisIdx a.1 w.1, Phase.conv
    (Phase.product (fun i : Fin a.1 =>
      projectEntry a w i (Wire.ask (base a) i j) (u i) (x i) (y i))) (amplitude a w y)

def numerator (j : Fin a.2.1) (u : Fin a.1 → ZMod (modulus a)) : Phase (modulus a) :=
  ∑ x : BasisIdx a.1 w.1, let c := component a w j u x
    Phase.conv c (Phase.conj c)

def denominator : ℕ := (modulus a ^ a.1)^2 * mass a w

namespace Realize
noncomputable section

theorem denominator_pos (h : OK a) (hp : Positive a w) :
    0 < denominator a w :=
  Nat.mul_pos (pow_pos (pow_pos (NeZero.pos _) _) _) (mass_pos a w h hp)

variable (h : OK a) (hp : Positive a w) (j : Fin a.2.1) (u : Fin a.1 → ZMod (modulus a))

theorem component_eq (x : BasisIdx a.1 w.1) :
    (∑ y : BasisIdx a.1 w.1,
      (∏ i, ((strategy a w h hp).measure i (table a h i j)).P (u i) (x i) (y i)) *
        (strategy a w h hp).ξ y) =
      Phase.eval (component a w j u x) /
        ((modulus a : ℂ) ^ a.1 * (Real.sqrt (mass a w : ℝ) : ℂ)) := by
  rw [component,Phase.eval_sum,Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro y _
  change (∏ i, projector a w i (table a h i j) (u i) (x i) (y i)) * state a w y = _
  simp only [projector_apply a w hp, state_apply, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, div_mul_div_comm, Phase.eval_conv, Phase.eval_product,
    amplitude_eq]
  rfl

omit [NeZero (modulus a)] in
theorem norm_den :
    ‖(modulus a : ℂ) ^ a.1 * (Real.sqrt (mass a w : ℝ) : ℂ)‖^2 =
      (denominator a w : ℝ) := by
  rw [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),denominator,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]

/-- A complex equality also certifies that the symbolic formula has zero imaginary part. -/
theorem probability_eq :
    Phase.eval (numerator a w j u) / (denominator a w : ℂ) =
      ((strategy a w h hp).probability (table a h) j u : ℂ) := by
  rw [numerator,Phase.eval_sum,Finset.sum_div,Factor.Strategy.probability,Complex.ofReal_sum]
  refine Finset.sum_congr rfl ?_
  intro x _
  rw [component_eq,norm_div,div_pow,norm_den,Complex.ofReal_div,Complex.ofReal_natCast]
  rw [Phase.eval_conv, Phase.eval_conj]
  exact congrArg (· / (denominator a w : ℂ)) (by
    rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    rfl)

include h hp

theorem probability_bounds :
    let z := Phase.eval (numerator a w j u) / (denominator a w : ℂ)
    z.im = 0 ∧ z.re ∈ Set.Icc (0 : ℝ) 1 := by
  let M := strategy a w h hp
  dsimp only
  rw [probability_eq a w h hp,Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨rfl,M.probability_nonneg _ _ _,?_⟩
  exact (Finset.single_le_sum (f := M.probability (table a h) j)
    (fun v _ => M.probability_nonneg _ _ v) (Finset.mem_univ u)).trans_eq
    (M.probability_total _ _)

theorem probability_losing (hu : (∑ i, u i) ≠ target a j) :
    Phase.eval (numerator a w j u) / (denominator a w : ℂ) = 0 := by
  let M := (strategy a w h hp).toPVM
  have hc : M.clause (table a h) (target a) j = 1 :=
    ((strategy a w h hp).clause_eq _ _ _).symm.trans (perfect a w h hp j)
  have hz := (M.fail_zero_iff _ _ _).mp ((M.clause_iff _ _ _).mp hc) u hu
  rw [probability_eq a w h hp,Factor.Strategy.probability_eq]
  change (M.probability (table a h) j u : ℂ) = 0
  rw [PVM.probability,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),Complex.ofReal_zero]

theorem probability_total :
    ∑ v, Phase.eval (numerator a w j v) / (denominator a w : ℂ) = 1 := by
  simp_rw [probability_eq a w h hp]
  rw [← Complex.ofReal_sum,Factor.Strategy.probability_total,Complex.ofReal_one]

theorem probability_perfect :
    (∑ v, if (∑ i, v i) = target a j then
      Phase.eval (numerator a w j v) / (denominator a w : ℂ) else 0) = 1 := by
  have he := congrArg Complex.ofReal (perfect a w h hp j)
  simp only [Factor.Strategy.clause,Complex.ofReal_sum,apply_ite Complex.ofReal,
    Complex.ofReal_zero,Complex.ofReal_one] at he
  simp_rw [probability_eq a w h hp]
  exact he

end
end Realize
end XG.Cyclic.Code
