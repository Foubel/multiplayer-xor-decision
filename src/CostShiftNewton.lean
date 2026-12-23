import CostShiftBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The binomial basis over ℚ and finite Newton expansions.
   These expansions apply at every integer, including negative integers. -/
namespace XG.RatPoly.Newton
open RightDiff

def coeff : ℕ → ℚ → ℚ
  | 0, _ => 1
  | r+1, t => coeff r t * (t - (r : ℚ)) / ((r : ℚ) + 1)

theorem coeff_zero (r : ℕ) : coeff (r+1) 0 = 0 := by
  induction r with
  | zero => simp [coeff]
  | succ r ih => rw [coeff, ih, zero_mul, zero_div]

theorem coeff_shift (r : ℕ) (t : ℚ) :
    coeff (r+1) (t+1) = ((t+1) / ((r : ℚ)+1)) * coeff r t := by
  induction r with
  | zero => simp [coeff]
  | succ r ih =>
    rw [coeff, ih, coeff.eq_2 t r]
    push_cast
    have h₁ : (r : ℚ)+1 ≠ 0 := by positivity
    have h₂ : (r : ℚ)+1+1 ≠ 0 := by positivity
    field_simp
    ring

theorem pascal (r : ℕ) (t : ℚ) :
    coeff (r+1) (t+1) = coeff (r+1) t + coeff r t := by
  rw [coeff_shift, coeff.eq_2 t r]
  have h : (r : ℚ)+1 ≠ 0 := by positivity
  field_simp
  ring

variable {G : Type} [Group G]

def interp (P : G → ℚ) (y : G) : ℕ → G → ℚ → ℚ
  | 0, _, _ => 0
  | k+1, g, t => interp P y k g t + coeff k t * iter P y k g

theorem interp_zero (P : G → ℚ) (y : G) (k : ℕ) (g : G) :
    interp P y (k+1) g 0 = P g := by
  induction k with
  | zero => simp [interp, coeff, iter]
  | succ k ih => rw [interp, ih, coeff_zero, zero_mul, add_zero]

theorem interp_succ (P : G → ℚ) (y : G) (k : ℕ) (g : G) (t : ℚ) :
    interp P y (k+1) g (t+1) = interp P y (k+1) g t + interp (D y P) y k g t := by
  induction k with
  | zero => simp [interp, coeff]
  | succ k ih =>
    rw [interp, ih, pascal, interp.eq_2 P y g t (k+1), interp.eq_2 (D y P) y g t k, iter_next]
    ring

theorem interp_exact (P : G → ℚ) (y : G) (k : ℕ) (h : iter P y k = 0)
    (g : G) (a : ℤ) : interp P y k g a = P (g * y ^ a) := by
  induction k generalizing P a with
  | zero =>
    rw [iter] at h
    rw [h]
    rfl
  | succ k ih =>
    rw [iter_next] at h
    let R : ℤ → ℚ := fun b => interp P y (k+1) g b - P (g * y ^ b)
    have step (b : ℤ) : R (b+1) = R b := by
      dsimp only [R]
      rw [Int.cast_add, Int.cast_one, interp_succ, ih (D y P) h b, zpow_add, zpow_one,
        ← mul_assoc]
      simp only [D]
      abel
    change interp P y (k+1) g a = P (g * y ^ a)
    apply sub_eq_zero.mp
    change R a = 0
    induction a using Int.induction_on with
    | zero => simp [R, interp_zero]
    | succ i hi => exact (step _).trans hi
    | pred i hi =>
      rw [← step, sub_add_cancel]
      exact hi

end XG.RatPoly.Newton
