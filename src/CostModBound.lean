import CostModMinor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Majorant intégral par la formule de Leibniz. La taille du mineur est au
plus le nombre de variables, quelle que soit la quantité d'équations.
-/
namespace XG.RatPoly.Modular

private def absolute : ℤ →* ℕ where
  toFun := Int.natAbs
  map_one' := rfl
  map_mul' := Int.natAbs_mul

/-- Borne factorielle valable également pour le déterminant vide. -/
theorem det_bound {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (M : ℕ)
    (h : ∀ i j, (B i j).natAbs ≤ M) :
    B.det.natAbs ≤ k.factorial * M^k := by
  rw [Matrix.det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin k), M^k := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Int.cast_id,Int.natAbs_mul,Int.units_natAbs,one_mul]
      change absolute (∏ i, B (σ i) i) ≤ _
      rw [map_prod]
      exact (Finset.prod_le_prod (g := fun _ => M) (fun i _ => h (σ i) i)).trans_eq
        (by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin])
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,smul_eq_mul]

theorem bit_bound {k N : ℕ} (hk : k ≤ N) (d : ℕ) :
    k*k + d*k + 1 ≤ (N+2)^2 * (d+1) := by
  have h₁ := Nat.mul_le_mul hk hk
  have h₂ := Nat.mul_le_mul_left d hk
  nlinarith [Nat.zero_le (N^2*d)]

theorem factorial_bound (k d : ℕ) :
    k.factorial * (2^d)^k ≤ 2^(k*k+d*k) := by
  rw [pow_add,pow_mul,pow_mul]
  exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k))

variable {I J : Type} [Fintype J] (A : J → I → ℤ)

theorem minor_bound {k : ℕ} (rows : Fin k ↪ I) (cols : Fin k ↪ J) (d b : ℕ)
    (hA : ∀ j i, (A j i).natAbs ≤ 2^d)
    (hb : (Fintype.card J + 2)^2 * (d+1) ≤ b) :
    (submatrix A rows cols).det.natAbs ≤ 2^(b-1) := by
  have hk : k ≤ Fintype.card J := by
    simpa using Fintype.card_le_of_injective cols cols.injective
  have hc := (bit_bound hk d).trans hb
  refine (det_bound _ (2^d) (fun i j => hA (cols j) (rows i))).trans ?_
  exact (factorial_bound k d).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

#print axioms XG.RatPoly.Modular.minor_bound
end XG.RatPoly.Modular
