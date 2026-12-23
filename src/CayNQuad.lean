import DifferenceTest
import Primitive
import Words
import Mathlib.Tactic.Ring

/-!
Les coefficients de degré deux se calculent par primitive discrète.
On utilise la filtration par les puissances de l'idéal d'augmentation,
sans identification à la série centrale descendante.
-/
namespace XG.Cayley.Nec
noncomputable section

variable {E F : Type}

/-- Deux fonctions qui coïncident à l'unité et ont les mêmes différences
sur les pas positifs coïncident sur le groupe libre. -/
theorem eq_by_steps (u v : FreeGroup E → ℤ) (h₁ : u 1 = v 1)
    (h : ∀ w i, u (w * FreeGroup.of i) - u w = v (w * FreeGroup.of i) - v w)
    (w : FreeGroup E) : u w = v w := by
  have H (z : FreeGroup E) : ∀ a, u (a*z) - u a = v (a*z) - v a := by
    induction z using FreeGroup.induction_on with
    | one => simp
    | of i => exact fun a => h a i
    | inv_of i ih =>
      intro a
      have e := ih (a * (FreeGroup.of i)⁻¹)
      rw [inv_mul_cancel_right] at e
      omega
    | mul x y hx hy =>
      intro a
      have h' := hy (a*x)
      rw [← mul_assoc]
      have h'' := hx a
      omega
  have e := H w 1
  rw [one_mul] at e
  omega

/-- Exposant pondéré. -/
def linear (f : E → ℤ) (w : FreeGroup E) :=
  (FreeGroup.lift (fun i => Multiplicative.ofAdd (f i)) w).toAdd

/-- Coefficient croisé, normalisé à zéro sur les générateurs. -/
def quad (f g : E → ℤ) : FreeGroup E → ℤ :=
  Prim.integrate fun i w => linear f w * g i

variable (f g r : E → ℤ)

@[simp] theorem linear_one : linear f 1 = 0 := by simp [linear]

@[simp] theorem linear_of (i : E) : linear f (FreeGroup.of i) = f i := by simp [linear]

theorem linear_mul (x y : FreeGroup E) : linear f (x*y) = linear f x + linear f y := by
  simp [linear]

@[simp] theorem quad_one : quad f g 1 = 0 := Prim.integrate_one _

theorem quad_step (w : FreeGroup E) (i : E) :
    quad f g (w * FreeGroup.of i) = quad f g w + linear f w * g i :=
  Prim.integrate_letter _ _ _

theorem quad_mul (x y : FreeGroup E) :
    quad f g (x*y) = quad f g x + quad f g y + linear f x * linear g y := by
  refine eq_by_steps (fun w => quad f g (x*w))
    (fun w => quad f g x + quad f g w + linear f x * linear g w) (by simp) ?_ y
  intro w i
  simp only [← mul_assoc,quad_step,linear_mul,linear_of]
  ring

theorem linear_add (w : FreeGroup E) : linear (f+g) w = linear f w + linear g w := by
  refine eq_by_steps _ (fun z => linear f z + linear g z) (by simp) ?_ w
  intro z i
  simp only [linear_mul,linear_of,Pi.add_apply]
  ring

theorem quad_add_left (w : FreeGroup E) :
    quad (f+g) r w = quad f r w + quad g r w := by
  refine eq_by_steps _ (fun z => quad f r z + quad g r z) (by simp) ?_ w
  intro z i
  simp only [quad_step,linear_add]
  ring

theorem quad_add_right (w : FreeGroup E) :
    quad r (f+g) w = quad r f w + quad r g w := by
  refine eq_by_steps _ (fun z => quad r f z + quad r g z) (by simp) ?_ w
  intro z i
  simp only [quad_step,Pi.add_apply]
  ring

theorem quad_swap (w : FreeGroup E) :
    quad f g w + quad g f w = linear f w * linear g w - linear (f*g) w := by
  refine eq_by_steps (fun z => quad f g z + quad g f z)
    (fun z => linear f z * linear g z - linear (f*g) z) (by simp) ?_ w
  intro z i
  simp only [quad_step,linear_mul,linear_of,Pi.mul_apply]
  ring

theorem linear_zero (w : FreeGroup E) : linear 0 w = 0 := by
  refine eq_by_steps _ (fun _ => 0) (by simp) ?_ w
  intro z i
  simp [linear_mul]

theorem linear_map (q : F → E) (w : FreeGroup F) :
    linear f (FreeGroup.map q w) = linear (f ∘ q) w := by
  refine eq_by_steps (fun z => linear f (FreeGroup.map q z)) _ (by simp) ?_ w
  intro z i
  simp [linear_mul]

theorem quad_map (q : F → E) (w : FreeGroup F) :
    quad f g (FreeGroup.map q w) = quad (f ∘ q) (g ∘ q) w := by
  refine eq_by_steps (fun z => quad f g (FreeGroup.map q z)) _ (by simp) ?_ w
  intro z i
  simp [quad_step,linear_map]

theorem linear_deep {w : FreeGroup E} (h : w ∈ delta (FreeGroup E) 2) :
    linear f w = 0 := by
  rw [← linear_one f]
  apply Jet.van_deep _ h
  intro x y
  funext a
  simp only [RightDiff.D,linear_mul,Pi.zero_apply]
  ring

theorem quad_deep {w : FreeGroup E} (h : w ∈ delta (FreeGroup E) 3) :
    quad f g w = 0 := by
  rw [← quad_one f g]
  apply Jet.van_deep _ h
  intro x y z
  funext a
  simp only [RightDiff.D,quad_mul,linear_mul,Pi.zero_apply]
  ring

open scoped Classical

def spot (a : E) (e : E) : ℤ := if a = e then 1 else 0

def count (w : FreeGroup E) (a : E) := linear (spot a) w

def U (w : FreeGroup E) (a b : E) := quad (spot a) (spot b) w

theorem count_eq [DecidableEq E] (w : FreeGroup E) (a : E) :
    count w a = (exponents E w).toAdd a := by
  refine eq_by_steps (linear (spot a)) (fun z => (exponents _ z).toAdd a) (by simp) ?_ w
  intro z i
  by_cases h : a = i <;> simp [linear_mul,exponents,spot,h]

theorem U_swap (w : FreeGroup E) {a b : E} (h : a ≠ b) :
    U w a b + U w b a = count w a * count w b := by
  have z : spot a * spot b = 0 := by
    funext i
    by_cases ha : a = i
    · subst i
      simp [spot,h.symm]
    · simp [spot,ha]
  rw [U,U,quad_swap,z,linear_zero,sub_zero]
  rfl

#print axioms XG.Cayley.Nec.quad_deep
#print axioms XG.Cayley.Nec.U_swap
end
end XG.Cayley.Nec
