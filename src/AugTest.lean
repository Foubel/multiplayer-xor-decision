import AugFun
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Ring

/-!
Les tests auxiliaires prennent leurs valeurs dans un anneau commutatif R.
Une différence dans une direction qui translate μ d'une constante et fixe ψ
transforme μ^n ψ en une combinaison explicite de tous les tests d'ordre < n.
Le terme de tête se lit sans aucune division.
-/

namespace XG.Aug
noncomputable section

variable {G R : Type} [Group G] [CommRing R]

def test (μ ψ : G → R) (n : ℕ) : ZR G →ₗ[ℤ] R :=
  extend (fun g => μ g ^ n * ψ g)

@[simp] theorem test_atom (μ ψ : G → R) (n : ℕ) (g : G) :
    test μ ψ n (atom g) = μ g ^ n * ψ g :=
  extend_atom _ _

@[simp] theorem test_zero (μ ψ : G → R) : test μ ψ 0 = extend ψ := by
  apply atom_ext
  intro g
  rw [test_atom, pow_zero, one_mul, extend_atom]

theorem test_mul_diff {μ ψ : G → R} {x : G} {t : R}
    (hμ : ∀ g, μ (g*x) = μ g + t) (hψ : ∀ g, ψ (g*x) = ψ g)
    (n : ℕ) (z : ZR G) :
    test μ ψ n (z * diff x) =
    ∑ k ∈ Finset.range n, t ^ (n-k) * n.choose k * test μ ψ k z := by
  induction z using atom_induction with
  | zero => simp
  | add s r hs hr =>
    simp only [add_mul, map_add, hs, hr, mul_add, Finset.sum_add_distrib]
  | smul a s hs =>
    rw [smul_mul_assoc, map_smul, hs, Finset.smul_sum]
    simp only [map_smul, mul_smul_comm]
  | basis g =>
    rw [atom_diff, map_sub, test_atom, test_atom, hμ, hψ, add_pow,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one, add_mul, add_sub_cancel_right, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [test_atom]
    ring

theorem test_mul_diff_vanish {μ ψ : G → R} {x : G} {t : R}
    (hμ : ∀ g, μ (g*x) = μ g + t) (hψ : ∀ g, ψ (g*x) = ψ g)
    (n : ℕ) (z : ZR G) (hz : ∀ k < n, test μ ψ k z = 0) :
    test μ ψ n (z * diff x) = 0 := by
  rw [test_mul_diff hμ hψ]
  exact Finset.sum_eq_zero (fun k hk => by rw [hz k (Finset.mem_range.mp hk), mul_zero])

theorem test_mul_diff_top {μ ψ : G → R} {x : G} {t : R}
    (hμ : ∀ g, μ (g*x) = μ g + t) (hψ : ∀ g, ψ (g*x) = ψ g)
    (n : ℕ) (z : ZR G) (hz : ∀ k < n, test μ ψ k z = 0) :
    test μ ψ (n+1) (z * diff x) = t * (n + 1 : R) * test μ ψ n z := by
  rw [test_mul_diff hμ hψ, Finset.sum_range_succ,
    Finset.sum_eq_zero (fun k hk => by rw [hz k (Finset.mem_range.mp hk), mul_zero]),
    zero_add, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right, Nat.cast_add,
    Nat.cast_one]

end
end XG.Aug
