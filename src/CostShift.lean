import CostShiftNewton

/- Integer-valued variation in the exponent preserves the polynomial degree
   whenever the degree of the exponent is at most the direction's depth. -/
namespace XG.RatPoly
open RightDiff

variable {G : Type} [Group G]

namespace Newton

theorem coeff_van {j : ℕ} {L : G → ℚ} (hL : Van (j+1) L) (r : ℕ) :
    Van (j*r+1) (fun g => coeff r (L g)) := by
  induction r with
  | zero =>
    rw [Nat.mul_zero]
    exact constant 0 1
  | succ r ih =>
    have h := product (j*r) j ih (plus hL (constant j (-(r : ℚ))))
    simpa only [Nat.mul_succ, Nat.add_zero, Pi.mul_def, Pi.add_def, coeff,
        sub_eq_add_neg, div_eq_mul_inv] using
      product (j*r+j) 0 h (constant 0 (((r : ℚ)+1)⁻¹))

theorem term_van {s j : ℕ} {P L : G → ℚ} (hP : Van (s+1) P) (hL : Van (j+1) L)
    {y : G} (hy : y ∈ delta G j) (r : ℕ) :
    Van (s+1) (fun g => coeff r (L g) * iter P y r g) := by
  have h := iter_van hP hy r
  by_cases hle : j*r ≤ s
  · rw [show s+1-j*r = s-j*r+1 by omega] at h
    have hm := product (j*r) (s-j*r) (coeff_van hL r) h
    rw [Nat.add_sub_of_le hle] at hm
    exact hm
  · rw [show s+1-j*r = 0 by omega, Van] at h
    simp only [h, Pi.zero_apply, mul_zero]
    exact vanZero _

theorem interp_van {s j : ℕ} {P L : G → ℚ} (hP : Van (s+1) P) (hL : Van (j+1) L)
    {y : G} (hy : y ∈ delta G j) (k : ℕ) :
    Van (s+1) (fun g => interp P y k g (L g)) := by
  induction k with
  | zero => exact vanZero _
  | succ k ih => exact plus ih (term_van hP hL hy k)

end Newton

open Newton

theorem shift {s j : ℕ} (hj : 0 < j) {P L : G → ℚ} (hP : Van (s+1) P)
    (hL : Van (j+1) L) {y : G} (hy : y ∈ delta G j) :
    ∃ Q : G → ℚ, Van (s+1) Q ∧
      ∀ (g : G) (a : ℤ), L g = (a : ℚ) → Q g = P (g * y ^ a) := by
  have h := iter_van hP hy (s+1)
  rw [Nat.sub_eq_zero_of_le (Nat.le_mul_of_pos_left _ hj), Van] at h
  refine ⟨fun g => interp P y (s+1) g (L g), interp_van hP hL hy _, ?_⟩
  intro g a ha
  dsimp only
  rw [ha]
  exact interp_exact P y _ h g a

#print axioms shift

end XG.RatPoly
