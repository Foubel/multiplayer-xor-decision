import EffectProduct
import EffectOrder
import EffectBorn

/-! A nearly perfect complete clause gives another-player realization of
each participating contraction on the state vector, with a sign. -/
namespace XG.Effect.POVM
noncomputable section
open Cancel
variable {k m n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem norm_bound {δ : ℝ} (hd : 0 ≤ δ) {u v : V} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hi : 4 * (1 - (1 + (inner ℂ u v).re) / 2) ≤ δ^2) : ‖u - v‖ ≤ δ := by
  apply (sq_le_sq₀ (norm_nonneg _) hd).mp
  rw [norm_sub_sq (𝕜 := ℂ)]
  change ‖u‖ ^ 2 - 2 * (inner ℂ u v).re + ‖v‖ ^ 2 ≤ δ ^ 2
  linarith only [hi,pow_le_pow_left₀ (norm_nonneg _) hu 2,pow_le_pow_left₀ (norm_nonneg _) hv 2]

variable (M : POVM k n V) (x : Fin k → Fin n) (z : ZMod 2)

theorem contract_at (s : List (Fin k)) : Contract (M.prodAt x s) :=
  contract_prod (U := fun j => M.A j (x j)) (fun j => M.contract j _) s

theorem contract_J : Contract (M.J x) := M.contract_at x _

def dual (i : Fin k) : V →L[ℂ] V := phase z • M.others x i

theorem dual_contract (i : Fin k) : Contract (M.dual x z i) := by
  intro u
  rw [dual,smul_apply,norm_smul,norm_phase,one_mul]
  exact M.contract_at x _ u

theorem dual_mul (i : Fin k) :
    M.A i (x i) (M.dual x z i M.ξ) = phase z • M.J x M.ξ := by
  rw [dual,smul_apply,map_smul,M.joint_others x i,mul_apply_eq_comp]

variable {δ : ℝ}

theorem signed_err (hd : 0 ≤ δ) (hp : 4 * (1 - M.pass x z) ≤ δ^2) :
    ‖M.ξ - phase z • M.J x M.ξ‖ ≤ δ := by
  rw [M.pass_eq] at hp
  apply norm_bound hd M.unit.le _ hp
  rw [norm_smul,norm_phase,one_mul]
  exact (M.contract_J x M.ξ).trans M.unit.le

theorem joint_err (hd : 0 ≤ δ) (hp : 4 * (1 - M.pass x z) ≤ δ^2) :
    ‖M.J x M.ξ - phase z • M.ξ‖ ≤ δ := by
  have hh : phase z * phase z = 1 := by unfold phase; split <;> simp
  have he := M.signed_err x z hd hp
  rw [norm_sub_rev] at he
  rw [← one_mul ‖_ - _‖,← norm_phase z,← norm_smul,smul_sub,smul_smul,hh,one_smul]
  exact he

theorem mirror (i : Fin k) (hd : 0 ≤ δ) (hp : 4 * (1 - M.pass x z) ≤ δ^2) :
    Mirror (M.A i) M.ξ δ (x i) := by
  refine ⟨M.dual x z i,M.dual_contract _ _ _,fun y => (M.a_others x i y).smul_right _,?_,?_⟩
  · apply norm_bound hd ((M.contract i _ _).trans M.unit.le)
      ((M.dual_contract x z i _).trans M.unit.le)
    rw [M.a_herm i (x i) _ _,M.dual_mul x z i,← M.pass_eq]
    exact hp
  · rw [M.dual_mul x z i,norm_sub_rev]
    exact M.signed_err x z hd hp

theorem pass_le : M.pass x z ≤ 1 := by
  rw [← M.probability_total x]
  apply Finset.sum_le_sum
  intro a _
  split
  · exact le_rfl
  · exact M.probability_nonneg x a

end
end XG.Effect.POVM
