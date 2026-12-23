import SizeTensorShrink
import Tensor
import PvmKronecker

/- Keep the dimension of a signed permutation witness through the
   observable and local projective forms of the tensor strategy. -/
namespace XG.Size
open Tensor

variable {k m n : ℕ}

theorem witness_play (q : Table k m n) (t : Targets m) {d : ℕ} (hw : Witness q t d) :
    ∃ M : Play k n (Space k d), Local M ∧
      ∀ e, M.joint q e M.v = phase (t e) • M.v := by
  obtain ⟨_, s, hs, c, hc⟩ := hw
  let v := vec c
  have hv : v ≠ 0 := vec_ne c hc.1
  let z : ℂ := (↑‖v‖)⁻¹
  have hunit : ‖z • v‖ = 1 := by
    unfold z
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨fromUnit s hs _ hunit, is_local s hs _ hunit, ?_⟩
  intro e
  change ((List.finRange k).map fun i => U s hs i (q i e)).prod (z • v) =
    phase (t e) • z • v
  rw [map_smul, smul_comm (phase (t e))]
  apply congrArg (fun w : Space k d => z • w)
  ext a
  rw [product_apply _ _ _ _ _ (List.nodup_finRange k)]
  simp only [List.mem_finRange, ite_true]
  change amp (c (fun i => s i (q i e) (a i))) = phase (t e) * amp (c a)
  rw [hc.2, amp_shift]

theorem witness_factors (q : Table k m n) (t : Targets m) {d : ℕ} (hw : Witness q t d) :
    0 < d ∧ ∃ M : Binary.Factor.Strategy k n (fun _ => d), ∀ j, M.clause q t j = 1 := by
  obtain ⟨V, hV, hclause⟩ := (Binary.tensor_dim_iff q t d).mpr (witness_play q t hw)
  obtain ⟨M, rfl⟩ := (Binary.Factor.local_iff hw.1).mp hV
  exact ⟨hw.1, M, fun j => (M.clause_eq q t j).trans (hclause j)⟩

#print axioms witness_factors
end XG.Size
