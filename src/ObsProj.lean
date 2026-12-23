import Reference

/-! Observables and binary projective measurements on the same inner product space.
The outcome `false` corresponds to the eigenvalue +1. -/
namespace XG.Ref
noncomputable section
universe u

variable {k n : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private def spectral (A : V →L[ℂ] V) : Bool → V →L[ℂ] V
  | false => (2 : ℂ)⁻¹ • (1 + A)
  | true => (2 : ℂ)⁻¹ • (1 - A)

private theorem plus_apply (A : V →L[ℂ] V) (v : V) :
    spectral A false v = (2 : ℂ)⁻¹ • (v + A v) := rfl

private theorem minus_apply (A : V →L[ℂ] V) (v : V) :
    spectral A true v = (2 : ℂ)⁻¹ • (v - A v) := rfl

private theorem half (v : V) : (2 : ℂ)⁻¹ • (v + v) = v := by
  rw [← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

private theorem spectral_comm {A B : V →L[ℂ] V} (h : Commute A B) (b : Bool) :
    Commute (spectral A b) B := by
  cases b
  · exact ((Commute.one_left B).add_left h).smul_left (2 : ℂ)⁻¹
  · exact ((Commute.one_left B).sub_left h).smul_left (2 : ℂ)⁻¹

theorem Obs.to_projectors (M : Obs k n V) :
    ∃ P : Binary.Large.Model k n V, P.Projective ∧ P.ξ = M.ψ ∧
      ∀ i x, P.P i x false - P.P i x true = M.X i x := by
  let P : Binary.Large.Model k n V := {
    ξ := M.ψ
    unit := M.unit
    P i x := spectral (M.X i x)
    total i x v := by
      rw [plus_apply, minus_apply, ← smul_add, add_add_sub_cancel, half]
    cross i j h x y b c v := by
      have e := spectral_comm (M.cross i j h x y).symm c
      exact DFunLike.congr_fun (spectral_comm e.symm b).eq v }
  have inv (i x v) : M.X i x (M.X i x v) = v := DFunLike.congr_fun (M.sq i x) v
  have pos (i x v) : M.X i x (P.P i x false v) = P.P i x false v := by
    change M.X i x (spectral (M.X i x) false v) = spectral (M.X i x) false v
    rw [plus_apply, map_smul, map_add, inv, add_comm]
  have neg (i x v) : M.X i x (P.P i x true v) = -P.P i x true v := by
    change M.X i x (spectral (M.X i x) true v) = -spectral (M.X i x) true v
    rw [minus_apply, map_smul, map_sub, inv, ← neg_sub v (M.X i x v), smul_neg]
  refine ⟨P, ⟨?_, ?_⟩, rfl, ?_⟩
  · intro i x b v
    change spectral (M.X i x) b (P.P i x b v) = P.P i x b v
    cases b
    · rw [plus_apply, pos, half]
    · rw [minus_apply, neg, sub_neg_eq_add, half]
  · intro i x v w
    have e := M.adj i x (P.P i x false v) (P.P i x true w)
    rw [pos, neg, inner_neg_right] at e
    exact neg_eq_self.mp e.symm
  · intro i x
    apply ContinuousLinearMap.ext
    intro v
    change spectral (M.X i x) false v - spectral (M.X i x) true v = M.X i x v
    rw [plus_apply, minus_apply, ← smul_sub,
      show v + M.X i x v - (v - M.X i x v) = M.X i x v + M.X i x v by abel, half]

theorem from_projectors (P : Binary.Large.Model k n V) (hp : P.Projective) :
    ∃ M : Obs k n V, P.ξ = M.ψ ∧
      ∀ i x, P.P i x false - P.P i x true = M.X i x := by
  have adj (i x b v w) : inner ℂ (P.P i x b v) w = inner ℂ v (P.P i x b w) := by
    have e : inner ℂ (P.P i x true v) (P.P i x false w) = 0 :=
      inner_eq_zero_symm.mp (hp.orth i x w v)
    calc
      _ = inner ℂ (P.P i x b v) (P.P i x false w + P.P i x true w) := by rw [P.total]
      _ = inner ℂ (P.P i x false v + P.P i x true v) (P.P i x b w) := by
        cases b <;> rw [inner_add_right, inner_add_left, hp.orth, e]
      _ = _ := by rw [P.total]
  refine ⟨⟨P.ξ, P.unit, fun i x => P.P i x false - P.P i x true, ?_, ?_, ?_⟩,
    rfl, fun _ _ => rfl⟩
  · intro i x v w
    change inner ℂ (P.P i x false v - P.P i x true v) w =
      inner ℂ v (P.P i x false w - P.P i x true w)
    rw [inner_sub_left, inner_sub_right, adj, adj]
  · intro i x
    have total : P.P i x false + P.P i x true = 1 := ContinuousLinearMap.ext (P.total i x)
    have idem (b) : P.P i x b * P.P i x b = P.P i x b :=
      ContinuousLinearMap.ext (hp.idem i x b)
    have ft : P.P i x false * P.P i x true = 0 := by
      apply add_left_cancel (a := P.P i x false * P.P i x false)
      rw [← mul_add, total, mul_one, add_zero, idem]
    have tf : P.P i x true * P.P i x false = 0 := by
      apply add_right_cancel (b := P.P i x true * P.P i x true)
      rw [← mul_add, total, mul_one, zero_add, idem]
    rw [sub_mul, mul_sub, mul_sub, ft, tf, idem, idem, sub_zero, zero_sub, sub_neg_eq_add, total]
  · intro i j h x y
    have e (b c) : Commute (P.P i x b) (P.P j y c) :=
      ContinuousLinearMap.ext (P.cross i j h x y b c)
    exact ((e false false).sub_right (e false true)).sub_left
      ((e true false).sub_right (e true true))

end
end XG.Ref
