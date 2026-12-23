import Reference

/-! Finite tensor strategies in observable form. The local matrix acts on
its own coordinate via Factor.act, the continuous map of Factor.lin.
Both translations preserve the local dimensions and the state vector. -/
namespace XG.Ref
noncomputable section
open XG.Binary.Factor

variable {k m n : ℕ}

def tensor (q : Table k m n) (t : Targets m) : Prop :=
  ∃ d : Fin k → ℕ, (∀ i, 0 < d i) ∧
    ∃ ψ : Hilbert d, ‖ψ‖ = 1 ∧
    ∃ Y : ∀ i, Fin n → Matrix (Fin (d i)) (Fin (d i)) ℂ,
      (∀ i x, (Y i x).conjTranspose = Y i x) ∧
      (∀ i x, Y i x * Y i x = 1) ∧
      ∀ e, Obs.sign (t e) •
        ((List.finRange k).map (fun i => act (d := d) i (Y i (q i e)))).prod ψ = ψ

namespace FiniteObs
variable {D : ℕ}

def observable (M : Measurement D) : Mat D := M.P false - M.P true

theorem adjoint (M : Measurement D) : (observable M).conjTranspose = observable M := by
  rw [observable, Matrix.conjTranspose_sub, M.adj, M.adj]

theorem square (M : Measurement D) : observable M * observable M = 1 := by
  have h₀ : M.P false * M.P true = 0 := by
    have h : M.P false * (M.P false + M.P true) = M.P false := by rw [M.total,mul_one]
    rw [mul_add,M.idem] at h
    exact add_left_cancel (h.trans (add_zero _).symm)
  have h₁ : M.P true * M.P false = 0 := by
    have h : M.P true * (M.P false + M.P true) = M.P true := by rw [M.total,mul_one]
    rw [mul_add,M.idem] at h
    exact add_right_cancel (h.trans (zero_add _).symm)
  rw [observable,sub_mul,mul_sub,mul_sub,M.idem,M.idem,h₀,h₁,
    sub_zero,zero_sub,sub_neg_eq_add,M.total]

private theorem half (A : Mat D) : (2 : ℂ)⁻¹ • (A + A) = A := by
  rw [← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

def cut (A : Mat D) : Bool → Mat D
  | false => (2 : ℂ)⁻¹ • (1 + A)
  | true => (2 : ℂ)⁻¹ • (1 - A)

def measurement (A : Mat D) (ha : A.conjTranspose = A) (hs : A * A = 1) :
    Measurement D where
  P := cut A
  total := by rw [cut,cut,← smul_add,add_add_sub_cancel,half]
  idem := by
    intro b
    cases b
    · rw [cut,smul_mul_assoc,mul_smul_comm,add_mul,one_mul,mul_add,mul_one,hs,
        add_comm A 1,half]
    · rw [cut,smul_mul_assoc,mul_smul_comm,sub_mul,one_mul,mul_sub,mul_one,hs,
        ← neg_sub 1 A,sub_neg_eq_add,half]
  adj := by
    intro b
    cases b <;> simp [cut,Matrix.conjTranspose_smul,ha]

theorem recover (A : Mat D) (ha : A.conjTranspose = A) (hs : A * A = 1) :
    observable (measurement A ha hs) = A := by
  change cut A false - cut A true = A
  rw [cut,cut,← smul_sub,show 1 + A - (1 - A) = A + A by abel,half]

variable {d : Fin k → ℕ} (M : Strategy k n d)

theorem local_action (i : Fin k) (x : Fin n) (u : Hilbert d) :
    act i (observable (M.measure i x)) u = M.toPVM.toPlay.U i x u := by
  change _ = act i ((M.measure i x).P false) u - act i ((M.measure i x).P true) u
  rw [eq_sub_iff_add_eq,← act_add,observable,sub_add_cancel]

theorem joint_action (q : Table k m n) (e : Fin m) (u : Hilbert d) :
    ((List.finRange k).map (fun i => act (d := d) i (observable (M.measure i (q i e))))).prod u =
      M.toPVM.toPlay.joint q e u := by
  unfold Play.joint
  generalize List.finRange k = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,mul_apply_eq_comp,
      LinearIsometryEquiv.coe_mul,Function.comp_apply,ih,local_action]

private theorem signed_eq (a : ZMod 2) (u v : Hilbert d) :
    Obs.sign a • u = v ↔ u = phase a • v := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h a with rfl | rfl
  · simp [Obs.sign,phase]
  · simp [Obs.sign,phase,show (1 : ZMod 2).val = 1 by decide,neg_eq_iff_eq_neg]

theorem fixed_iff (q : Table k m n) (t : Targets m) (e : Fin m) :
    Obs.sign (t e) • ((List.finRange k).map
      (fun i => act (d := d) i (observable (M.measure i (q i e))))).prod M.ξ = M.ξ ↔
      M.clause q t e = 1 := by
  rw [joint_action,signed_eq,M.clause_eq,M.toPVM.perfect_iff]
  rfl

end FiniteObs

open FiniteObs

theorem tensor_iff (q : Table k m n) (t : Targets m) :
    tensor q t ↔ Binary.Factor.Perfect q t := by
  constructor
  · rintro ⟨d,hd,ψ,hψ,Y,ha,hs,h⟩
    let M : Strategy k n d := ⟨ψ,hψ,fun i x => measurement (Y i x) (ha i x) (hs i x)⟩
    refine ⟨d,hd,M,fun e => (fixed_iff M q t e).mp ?_⟩
    simpa only [M,recover] using h e
  · rintro ⟨d,hd,M,h⟩
    exact ⟨d,hd,M.ξ,M.unit,fun i x => observable (M.measure i x),
      fun i x => adjoint _,fun i x => square _,fun e => (fixed_iff M q t e).mpr (h e)⟩

#print axioms tensor_iff
end
end XG.Ref
