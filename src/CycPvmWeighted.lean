/-
Adapted from the finite projective families of Xor4/Quantum.lean,
Fouad Belhia (2026), Apache License 2.0. See LICENSE and NOTICE.
Modified to use bounded operators in arbitrary Hilbert space universes.
-/
import CycPvmBase

namespace XG.Cyclic
noncomputable section

variable {r : ℕ} [NeZero r]
variable {V I J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

variable {P : I → V →L[ℂ] V} {Q : J → V →L[ℂ] V}

def jointPair (P : I → V →L[ℂ] V) (Q : J → V →L[ℂ] V) (s : I × J) :
    V →L[ℂ] V := P s.1 * Q s.2

lemma Projections.jointPair_of_commute (hP : Projections P) (hQ : Projections Q)
    (hc : ∀ i j, Commute (P i) (Q j)) : Projections (jointPair P Q) where
  adj s x y := by
    rw [jointPair, mul_apply_eq_comp, hP.adj, hQ.adj, ← mul_apply_eq_comp,
      (hc _ _).symm.eq]
  pair a b := by
    rw [jointPair, jointPair, (hc _ _).symm.mul_mul_mul_comm, hP.pair, hQ.pair]
    by_cases h : a.1 = b.1 <;> by_cases k : a.2 = b.2 <;>
      simp [Prod.ext_iff, h, k]
  unit := by
    rw [Fintype.sum_prod_type]
    simp only [jointPair, ← Finset.mul_sum, hQ.unit, mul_one, hP.unit]

def weighted (P : I → V →L[ℂ] V) (f : I → ℂ) : V →L[ℂ] V :=
  ∑ i, f i • P i

lemma Projections.weighted_one (hP : Projections P) :
    weighted P (fun _ => 1) = 1 := by simp [weighted, hP.unit]

lemma Projections.weighted_mul (hP : Projections P) (f g : I → ℂ) :
    weighted P f * weighted P g = weighted P (fun i => f i * g i) := by
  unfold weighted
  rw [Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, mul_smul_comm, hP.pair, ite_eq_left rfl, smul_smul]
  · intro j _ hj
    rw [smul_mul_assoc, mul_smul_comm, hP.pair, ite_eq_right (Ne.symm hj),
      smul_zero, smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

omit [DecidableEq I] [DecidableEq J] in
lemma weighted_jointPair (P : I → V →L[ℂ] V) (Q : J → V →L[ℂ] V) (f : I → ℂ) (g : J → ℂ) :
    weighted P f * weighted Q g = weighted (jointPair P Q) (fun s => f s.1 * g s.2) := by
  unfold weighted
  rw [Finset.sum_mul, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rfl

omit [DecidableEq I] [DecidableEq J] in
lemma weighted_commute (hc : ∀ i j, Commute (P i) (Q j)) (f : I → ℂ) (g : J → ℂ) :
    Commute (weighted P f) (weighted Q g) := by
  show weighted P f * weighted Q g = weighted Q g * weighted P f
  rw [weighted_jointPair, weighted_jointPair]
  simp only [weighted, Fintype.sum_prod_type, jointPair]
  rw [Finset.sum_comm]
  exact Fintype.sum_congr _ _ fun j => Fintype.sum_congr _ _ fun i => by
    rw [(hc i j).eq, mul_comm (f i)]

/-- Identité de Pythagore avec des coefficients quelconques. -/
lemma Projections.norm_weighted (hP : Projections P) (f : I → ℂ) (v : V) :
    ‖weighted P f v‖ ^ 2 = ∑ i, ‖f i‖ ^ 2 * ‖P i v‖ ^ 2 := by
  have he : weighted P f v = ∑ i, f i • P i v := by
    simp only [weighted, sum_apply, smul_apply]
  rw [he, ← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_self_eq_norm_sq, norm_smul, mul_pow]
  · intro j _ hj
    rw [inner_smul_left, inner_smul_right, hP.adj, ← mul_apply_eq_comp, hP.pair,
      ite_eq_right (Ne.symm hj)]
    simp
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma Projections.total_mass (hP : Projections P) (v : V) :
    ∑ i, ‖P i v‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa only [hP.weighted_one, one_apply_eq_self, norm_one, one_pow, one_mul] using
    (hP.norm_weighted (fun _ => 1) v).symm

/-- Unitaire d'une mesure pondérée par un caractère. -/
def Projections.unitary (hP : Projections P) (z : I → ZMod r) : V ≃ₗᵢ[ℂ] V where
  toLinearMap := (weighted P (fun i => root (z i))).toLinearMap
  invFun := weighted P (fun i => root (-z i))
  left_inv x := by
    change weighted P _ (weighted P _ x) = _
    rw [← mul_apply_eq_comp, hP.weighted_mul]
    simp only [← root_add, neg_add_cancel, root_zero, hP.weighted_one, one_apply_eq_self]
  right_inv x := by
    change weighted P _ (weighted P _ x) = _
    rw [← mul_apply_eq_comp, hP.weighted_mul]
    simp only [← root_add, add_neg_cancel, root_zero, hP.weighted_one, one_apply_eq_self]
  norm_map' x := by
    change ‖weighted P _ x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hP.norm_weighted]
    simp only [norm_root, one_pow, one_mul, hP.total_mass]

lemma Projections.unitary_apply (hP : Projections P) (z : I → ZMod r) (v : V) :
    hP.unitary z v = weighted P (fun i => root (z i)) v := rfl

lemma Projections.unitary_commute (hP : Projections P) (hQ : Projections Q)
    (hc : ∀ i j, Commute (P i) (Q j)) (s : I → ZMod r) (t : J → ZMod r) :
    Commute (hP.unitary s) (hQ.unitary t) := by
  apply LinearIsometryEquiv.ext
  intro v
  exact congrArg (fun M : V →L[ℂ] V => M v)
    (weighted_commute hc (fun i => root (s i)) (fun j => root (t j))).eq

/-- Probabilité des sorties interdites, pour un vecteur unitaire. -/
def losingMass (P : I → V →L[ℂ] V) (z : I → ZMod r) (t : ZMod r) (v : V) : ℝ :=
  ∑ i, if z i = t then 0 else ‖P i v‖ ^ 2

omit [NeZero r] [DecidableEq I] in
lemma losingMass_nonneg (P : I → V →L[ℂ] V) (z : I → ZMod r) (t : ZMod r) (v : V) :
    0 ≤ losingMass P z t v := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact le_rfl
  · exact sq_nonneg _

/-- Estimation de l'erreur quadratique sur le vecteur d'état. -/
lemma Projections.sq_error (hP : Projections P) (z : I → ZMod r) (t : ZMod r) (v : V) :
    ‖weighted P (fun i => root (z i)) v - root t • v‖ ^ 2 ≤ 4 * losingMass P z t v := by
  have he : weighted P (fun i => root (z i)) v - root t • v =
      weighted P (fun i => root (z i) - root t) v := by
    have hc : weighted P (fun _ => root t) = root t • (1 : V →L[ℂ] V) := by
      rw [weighted, ← Finset.smul_sum, hP.unit]
    have hs : weighted P (fun i => root (z i) - root t) =
        weighted P (fun i => root (z i)) - weighted P (fun _ => root t) := by
      simp only [weighted, sub_smul, Finset.sum_sub_distrib]
    rw [hs, hc, sub_apply, smul_apply, one_apply_eq_self]
  rw [he, hP.norm_weighted, losingMass, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : z i = t
  · simp [h]
  · rw [ite_eq_right h]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h₁ := norm_sub_le (root (z i)) (root t)
    rw [norm_root, norm_root] at h₁
    exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans (by norm_num)

theorem Projections.weighted_pow (hP : Projections P) (f : I → ℂ) (n : ℕ) :
    weighted P f ^ n = weighted P (fun i => f i ^ n) := by
  induction n with
  | zero => simp [hP.weighted_one]
  | succ n ih =>
    rw [pow_succ,ih,hP.weighted_mul]
    simp only [pow_succ]

theorem Projections.unitary_pow (hP : Projections P) (z : I → ZMod r) :
    (hP.unitary z)^r = 1 := by
  apply asOp_injective
  rw [map_pow,map_one]
  change weighted P (fun i => root (z i)) ^ r = 1
  simp only [hP.weighted_pow,root_power,hP.weighted_one]

theorem Projections.weighted_project (hP : Projections P) (f : I → ℂ) (i : I) (v : V) :
    weighted P f (P i v) = f i • P i v := by
  rw [← mul_apply_eq_comp,weighted,Finset.sum_mul,Finset.sum_eq_single i]
  · rw [smul_mul_assoc,hP.pair,ite_eq_left rfl,smul_apply]
  · intro j _ hj
    rw [smul_mul_assoc,hP.pair,ite_eq_right hj,smul_zero]
  · simp

theorem Projections.project_weighted (hP : Projections P) (f : I → ℂ) (i : I) (v : V) :
    P i (weighted P f v) = f i • P i v := by
  rw [← mul_apply_eq_comp,weighted,Finset.mul_sum,Finset.sum_eq_single i]
  · rw [mul_smul_comm,hP.pair,ite_eq_left rfl,smul_apply]
  · intro j _ hj
    rw [mul_smul_comm,hP.pair,ite_eq_right hj.symm,smul_zero]
  · simp

theorem Projections.apply_sum (hP : Projections P) (v : V) :
    ∑ i, P i v = v := by rw [← sum_apply,hP.unit,one_apply_eq_self]

theorem Projections.eigen_iff (hP : Projections P) (f : I → ℂ) (z : ℂ) (v : V) :
    weighted P f v = z • v ↔ ∀ i, f i ≠ z → P i v = 0 := by
  constructor
  · intro h i hi
    have H := hP.project_weighted f i v
    rw [h,map_smul] at H
    exact (smul_eq_zero.mp (show (f i-z) • P i v = 0 by rw [sub_smul,H,sub_self])).resolve_left
      (sub_ne_zero.mpr hi)
  · intro h
    rw [← hP.apply_sum v,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : f i = z
    · rw [hP.weighted_project,hi]
    · rw [h i hi,map_zero,smul_zero]

theorem Projections.reindex (hP : Projections P) (e : I ≃ J) (h : ∀ i, Q (e i) = P i) :
    Projections Q where
  adj i x y := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [h,hP.adj]
  pair a b := by
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,rfl⟩ := e.surjective b
    rw [h,h,hP.pair]
    simp [e.injective.eq_iff]
  unit := by
    rw [← e.sum_comp Q]
    simp only [h,hP.unit]

namespace PVM
variable {k n : ℕ} (M : PVM k n r V)

def toPlay : Play k n r V where
  v := M.ξ
  unit := M.unit
  U i x := (M.pvm i x).unitary id
  power i x := (M.pvm i x).unitary_pow id
  cross i j h x y :=
    (M.pvm i x).unitary_commute (M.pvm j y) (M.cross i j h x y) id id

theorem asOp_U (i : Fin k) (x : Fin n) :
    asOp (M.toPlay.U i x) = weighted (M.P i x) root := rfl

theorem U_apply (i : Fin k) (x : Fin n) (v : V) :
    M.toPlay.U i x v = ∑ a, root a • M.P i x a v := by
  rw [← asOp_apply,M.asOp_U,weighted,sum_apply]
  simp only [smul_apply]

end PVM

#print axioms PVM.toPlay
#print axioms Projections.eigen_iff
#print axioms Projections.sq_error
end
end XG.Cyclic
