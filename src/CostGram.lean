import CostGramFactor

/- The kernel of the integer Gram matrix equals the common kernel of all
   subsequence-counting linear forms. -/
namespace XG.RatPoly

theorem Gram.kernel {U I : Type} [Fintype U] [Fintype I] (F : U → I → ℤ) (x : I → ℤ) :
    (∀ i, ∑ j, x j * (∑ u, F u j * F u i) = 0) ↔ ∀ u, ∑ j, x j * F u j = 0 := by
  let b (u : U) := ∑ j, x j * F u j
  have column (i : I) :
      ∑ j, x j * (∑ u, F u j * F u i) = ∑ u, b u * F u i := by
    simp only [Finset.mul_sum, b, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  simp_rw [column]
  change (∀ i, ∑ u, b u * F u i = 0) ↔ ∀ u, b u = 0
  constructor
  · intro h
    have sq : ∑ u, b u ^ 2 = 0 := by
      calc
        _ = ∑ u, ∑ i, x i * (b u * F u i) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [pow_two]
          conv_lhs => rhs; unfold b
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
        _ = ∑ i, x i * (∑ u, b u * F u i) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
        _ = 0 := by simp [h]
    intro u
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp sq u (Finset.mem_univ _))
  · intro h i
    simp [h]

theorem gram_iff {k m n : ℕ} (q : Table k m n) (s : ℕ) (x : Ind k m s → ℤ) :
    (∀ i, ∑ j, x j * gram q s j i = 0) ↔ Fits q s x := by
  let _ := patternFT n s
  simp_rw [Gram.factor]
  exact Gram.kernel (fun u j => feature q s u ((cols k m s).get j)) x

#print axioms gram_iff

end XG.RatPoly
