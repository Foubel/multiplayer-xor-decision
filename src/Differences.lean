import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/- Multiplicative right differences. Neither the indexing group nor the
coefficient ring is required to commute. No augmentation ideal API used. -/
namespace RightDiff
variable {G R : Type*} [Group G] [Ring R]

def D (x : G) (f : G → R) : G → R := fun a => f (a*x) - f a

def Van : ℕ → (G → R) → Prop
  | 0, f => f = 0
  | n+1, f => ∀ x, Van n (D x f)

theorem vanZero (n : ℕ) : Van n (0 : G → R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Van]
    intro x
    have e : D x (0 : G → R) = 0 := by ext; simp [D]
    rwa [e]

theorem weaken {f : G → R} {n : ℕ} (h : Van n f) : Van (n+1) f := by
  induction n generalizing f with
  | zero => rw [Van] at h; rw [h]; exact vanZero _
  | succ n ih =>
    rw [Van] at h ⊢
    exact fun x => ih (h x)

theorem plus {f g : G → R} {n : ℕ} (hf : Van n f) (hg : Van n g) :
    Van n (f + g) := by
  induction n generalizing f g with
  | zero =>
    rw [Van] at *
    rw [hf, hg, zero_add]
  | succ n ih =>
    rw [Van] at hf hg ⊢
    intro x
    have e : D x (f+g) = D x f + D x g := by
      ext t
      simp only [D, Pi.add_apply]
      abel
    rw [e]
    exact ih (hf x) (hg x)

theorem leibniz (x : G) (f g : G → R) :
    D x (f*g) = D x f * (g + D x g) + f * D x g := by
  ext t
  simp only [D, Pi.add_apply, Pi.mul_apply]
  noncomm_ring

theorem product {f g : G → R} (m n : ℕ)
    (hf : Van (m+1) f) (hg : Van (n+1) g) : Van (m+n+1) (f*g) := by
  induction m generalizing n f g with
  | zero =>
    induction n generalizing g with
    | zero =>
      rw [Van] at hf hg
      rw [Nat.zero_add, Van]
      intro x
      have e : D x f = 0 := hf x
      have h : D x g = 0 := hg x
      rw [leibniz,e,h,zero_mul,mul_zero,zero_add]
      exact vanZero _
    | succ n ih =>
      rw [Van]
      intro x
      have e : D x f = 0 := hf x
      rw [leibniz,e,zero_mul,zero_add (f * D x g)]
      exact ih (hg x)
  | succ m ih =>
    induction n generalizing f g with
    | zero =>
      rw [Van]
      intro x
      have e : D x g = 0 := hg x
      rw [leibniz,e,add_zero,mul_zero,add_zero]
      exact ih 0 (hf x) hg
    | succ n ih' =>
      rw [Van]
      intro x
      rw [leibniz]
      apply plus
      · rw [Nat.succ_add m]
        exact ih (n+1) (hf x) (plus hg (weaken (hg x)))
      · exact ih' hf (hg x)

#print axioms RightDiff.leibniz
#print axioms RightDiff.product
end RightDiff

