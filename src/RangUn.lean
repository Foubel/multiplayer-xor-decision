/- Laurent calculation in Chaines.md. Tensor identity in the ambient ring.
   The filtered subcomplex and the general bar differential are not encoded here. -/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Ring

open LaurentPolynomial
open scoped TensorProduct
noncomputable section
namespace RankOne
abbrev R := LaurentPolynomial ℤ
def z : R := T 1 - 1
def aug : R →+* ℤ := eval₂ (RingHom.id ℤ) 1

@[simp] theorem evalConst (t : ℤ) : aug (C t) = t := by simp [aug]
@[simp] theorem evalZ : aug z = 0 := by simp [aug, z]
theorem zNe : z ≠ 0 := by
  have h := (Polynomial.toLaurent_ne_zero).2 (Polynomial.X_sub_C_ne_zero (1 : ℤ))
  simpa [z] using h
theorem augIdeal (f : R) : aug f = 0 ↔ z ∣ f := by
  constructor
  · intro hf
    obtain ⟨n, p, hp⟩ := exists_T_pow f
    have h : aug (Polynomial.toLaurent p) = 0 := by rw [hp, map_mul, hf, zero_mul]
    have root : p.IsRoot 1 := by
      simpa [aug, eval₂_toLaurent, Polynomial.eval₂_id, Polynomial.IsRoot] using h
    apply (isUnit_T (n : ℤ)).dvd_mul_right.mp
    rw [← hp]
    have hdiv := map_dvd Polynomial.toLaurent (Polynomial.dvd_iff_isRoot.mpr root)
    simpa [z] using hdiv
  · rintro ⟨a, rfl⟩
    rw [map_mul, evalZ, zero_mul]
theorem divisible (f : R) : z ∣ f - C (aug f) :=
  (augIdeal _).mp (by simp)
def divZ (f : R) := Classical.choose (divisible f)
def c (f : R) := aug (divZ f)
def D (f : R) := divZ f - C (c f)
theorem divSpec (f : R) : z * divZ f = f - C (aug f) :=
  (Classical.choose_spec (divisible f)).symm
theorem divMul (a : R) : divZ (z * a) = a := by
  apply mul_left_cancel₀ zNe
  rw [divSpec, map_mul, evalZ, zero_mul, map_zero, sub_zero]
theorem D_add (f a : R) : D (f+a) = D f + D a := by
  have h : divZ (f+a) = divZ f + divZ a := by
    apply mul_left_cancel₀ zNe
    rw [mul_add z, divSpec, divSpec, divSpec, map_add, map_add]
    ring
  unfold D c
  rw [h, map_add, map_add]
  ring
theorem D_aug (f : R) : aug (D f) = 0 := by simp [D, c]
theorem D_pow (k : ℕ) (f : R) (hf : z^(k+2) ∣ f) :
    z^(k+1) ∣ D f := by
  obtain ⟨a, rfl⟩ := hf
  unfold D c
  rw [pow_succ' z (k+1), mul_assoc, divMul, map_mul, map_pow, evalZ,
    zero_pow (Nat.succ_ne_zero _), zero_mul, map_zero, sub_zero]
  exact dvd_mul_right _ _

theorem leftTerm (f : R) (hf : aug f = 0) : z * D f = f - C (c f) * z := by
  unfold D
  rw [mul_sub, divSpec, hf, map_zero, sub_zero, mul_comm z (C _)]
theorem degOne (f : R) (hf : z^2 ∣ f) : z * D f = f := by
  obtain ⟨x, rfl⟩ := hf
  unfold D c
  rw [sq, mul_assoc, divMul, map_mul, evalZ, zero_mul, map_zero, sub_zero]
theorem defect (f a : R) (hf : aug f = 0) (ha : aug a = 0) :
    D (f*a) - D f * a = C (c f) * a := by
  obtain ⟨x, rfl⟩ := (augIdeal _).mp hf
  unfold D c
  rw [mul_assoc, divMul, divMul, map_mul, ha, mul_zero, map_zero]
  ring
theorem leading (f a : R) (hf : aug f = 0) (ha : aug a = 0) :
    ((z * D f) ⊗ₜ[ℤ] a) + z ⊗ₜ[ℤ] (D (f*a) - D f * a) = f ⊗ₜ[ℤ] a := by
  rw [leftTerm f hf, defect f a hf ha, ← LaurentPolynomial.smul_eq_C_mul,
      ← LaurentPolynomial.smul_eq_C_mul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul, sub_add_cancel]
#print axioms D_add
#print axioms D_aug
#print axioms D_pow
#print axioms degOne
#print axioms leading
end RankOne
