import SizeExtractMatrix

/-!
The Born distribution of a positive output is available in exact rational
arithmetic. The common denominator is the product of the mass and 4^k.
-/

namespace XG.Size
open Wire

variable (r : Raw) (w : Model)

def component (j : Fin r.2.1) (u : Fin r.1 → Bool) (a : BasisIdx r.1 w.1) : ℤ :=
  ∑ b : BasisIdx r.1 w.1,
    (∏ i : Fin r.1, projectEntry w i (ask r i j) (u i) (a i) (b i)) * amplitude w (vec b)

def numerator (j : Fin r.2.1) (u : Fin r.1 → Bool) : ℤ :=
  ∑ a : BasisIdx r.1 w.1, component r w j u a ^ 2

def denominator : ℕ := 4 ^ r.1 * mass r w

def probability (j : Fin r.2.1) (u : Fin r.1 → Bool) : ℚ :=
  (numerator r w j u : ℚ) / (denominator r w : ℚ)

namespace Realize
open Binary.Factor
noncomputable section

theorem denominator_pos (h : OK r) (hp : Positive r w) :
    0 < denominator r w := Nat.mul_pos (pow_pos (by decide) _) (mass_pos r w h hp)

theorem component_eq (h : OK r) (hp : Positive r w) (j : Fin r.2.1) (u : Fin r.1 → Bool)
    (a : BasisIdx r.1 w.1) :
    (∑ b : BasisIdx r.1 w.1,
      (∏ i, ((strategy r w h hp).measure i (table r h i j)).P (u i) (a i) (b i)) *
        (strategy r w h hp).ξ b) =
      (component r w j u a : ℂ) / (2 ^ r.1 * (Real.sqrt (mass r w : ℝ) : ℂ)) := by
  rw [component, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro b _
  change (∏ i, projector r w i (table r h i j) (u i) (a i) (b i)) * state r w b = _
  simp only [projector_apply,state_apply,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,div_mul_div_comm,Int.cast_mul,Int.cast_prod,table]

theorem norm_den : ‖(2 : ℂ) ^ r.1 * (Real.sqrt (mass r w : ℝ) : ℂ)‖^2 = (denominator r w : ℝ) := by
  rw [norm_mul,norm_pow,Complex.norm_two,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul,Nat.mul_comm, pow_mul,
    denominator,Nat.cast_mul,Nat.cast_pow]
  norm_num

theorem probability_eq (h : OK r) (hp : Positive r w) (j : Fin r.2.1)
    (u : Fin r.1 → Bool) :
    (probability r w j u : ℝ) =
      (strategy r w h hp).probability (table r h) j u := by
  rw [probability,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,numerator,
    Int.cast_sum,Finset.sum_div,Strategy.probability]
  refine Finset.sum_congr rfl ?_
  intro a _
  rw [component_eq,norm_div,div_pow,norm_den,Complex.norm_intCast,sq_abs,Int.cast_pow]

theorem probability_nonneg (h : OK r) (hp : Positive r w) (j : Fin r.2.1)
    (u : Fin r.1 → Bool) : 0 ≤ probability r w j u := by
  have hh : (0 : ℝ) ≤ probability r w j u := by
    rw [probability_eq r w h hp,Strategy.probability_eq]
    exact Binary.PVM.probability_nonneg _ _ _ _
  exact_mod_cast hh

theorem probability_total (h : OK r) (hp : Positive r w) (j : Fin r.2.1) :
    ∑ u, probability r w j u = 1 := by
  have hh : (∑ u, (probability r w j u : ℝ)) = 1 := by
    simp only [probability_eq r w h hp,Strategy.probability_eq,Binary.PVM.probability_total]
  exact_mod_cast hh

theorem probability_perfect (h : OK r) (hp : Positive r w) (j : Fin r.2.1) :
    (∑ u, if Binary.parity u = target r j then probability r w j u else 0) = 1 := by
  have hh : ((∑ u, if Binary.parity u = target r j then probability r w j u else 0 : ℚ) : ℝ) = 1 := by
    simp only [Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,probability_eq r w h hp]
    exact perfect r w h hp j
  exact_mod_cast hh

end
end Realize
end XG.Size

