import PvmMeasurements
import Telescope

/-! Probabilités jointes des issues et règle XOR. Les sommes portent sur
toutes les fonctions de joueurs vers Bool. La norme carrée est celle du
produit des projecteurs d'issue appliqué au vecteur d'état. -/
namespace XG.Binary
noncomputable section

variable {k m n d : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def bit (a : Bool) : ZMod 2 := if a then 1 else 0
def parity (a : Fin d → Bool) : ZMod 2 := ∑ i, bit (a i)

private def answers (d : ℕ) : Bool × (Fin d → Bool) ≃ (Fin (d+1) → Bool) :=
  Fin.consEquiv (fun _ => Bool)

private theorem parity_cons (b : Bool) (a : Fin d → Bool) :
    parity (answers d (b,a)) = bit b + parity a := by
  unfold parity
  rw [Fin.sum_univ_succ]
  simp [answers,Fin.consEquiv_apply]

private theorem toggle (a : ZMod 2) : a + 1 + 1 = a := by
  rw [add_assoc,show (1:ZMod 2) + 1 = 0 by decide,add_zero]

private theorem one_plus (a b : ZMod 2) : (1+a=b) ↔ a=b+1 := by
  rw [add_comm]
  constructor
  · intro h
    rw [← h,toggle]
  · intro h
    rw [h,toggle]

namespace PVM
variable (M : PVM k n V) (x : Fin k → Fin n)

/-- Produit des projections. Le paramètre f sert à la récurrence sur le
nombre de joueurs, et vaut l'identité dans la distribution finale. -/
def project (f : Fin d → Fin k) (a : Fin d → Bool) : V →L[ℂ] V :=
  ((List.finRange d).map (fun i => M.P (f i) (x (f i)) (a i))).prod

def joint (f : Fin d → Fin k) : V ≃ₗᵢ[ℂ] V :=
  ((List.finRange d).map (fun i => M.U (f i) (x (f i)))).prod

def mass (f : Fin d → Fin k) (t : ZMod 2) (u : V) : ℝ :=
  ∑ a : Fin d → Bool, if parity a = t then ‖M.project x f a u‖^2 else 0

private theorem next_ne {f : Fin (d+1) → Fin k} (h : Function.Injective f) (j : Fin d) :
    f 0 ≠ f (Fin.succ j) := by
  intro e
  exact Fin.succ_ne_zero j (h e).symm

private theorem next_inj {f : Fin (d+1) → Fin k} (h : Function.Injective f) :
    Function.Injective (f ∘ Fin.succ) := h.comp (Fin.succ_injective d)

private theorem project_cons {f : Fin (d+1) → Fin k} (hf : Function.Injective f)
    (b : Bool) (a : Fin d → Bool) (u : V) :
    M.project x f (answers d (b,a)) u =
      M.project x (f ∘ Fin.succ) a (M.P (f 0) (x (f 0)) b u) := by
  have comm : Commute (M.P (f 0) (x (f 0)) b) (M.project x (f ∘ Fin.succ) a) := by
    apply Commute.list_prod_right
    intro T ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact ContinuousLinearMap.ext (M.cross _ _ (next_ne hf j) _ _ _ _)
  have he : M.project x f (answers d (b,a)) =
      M.P (f 0) (x (f 0)) b * M.project x (f ∘ Fin.succ) a := by
    unfold project
    rw [List.finRange_succ]
    simp [answers,Fin.consEquiv_apply,Function.comp_def]
  rw [he,comm.eq]
  rfl

theorem mass_cons {f : Fin (d+1) → Fin k} (hf : Function.Injective f)
    (t : ZMod 2) (u : V) :
    M.mass x f t u =
      M.mass x (f ∘ Fin.succ) t (M.P (f 0) (x (f 0)) false u) +
      M.mass x (f ∘ Fin.succ) (t+1) (M.P (f 0) (x (f 0)) true u) := by
  unfold mass
  rw [← Equiv.sum_comp (answers d),Fintype.sum_prod_type,Fintype.sum_bool,add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    rw [parity_cons, project_cons M x hf]
    simp [bit]
  · apply Finset.sum_congr rfl
    intro a _
    rw [parity_cons,project_cons M x hf,show bit true = 1 from rfl]
    simp only [one_plus]

theorem mass_zero (f : Fin 0 → Fin k) (t : ZMod 2) (u : V) :
    M.mass x f t u = if 0 = t then ‖u‖^2 else 0 := by
  simp [mass,project,parity]

theorem normalization {f : Fin d → Fin k} (hf : Function.Injective f)
    (t : ZMod 2) (u : V) : M.mass x f t u + M.mass x f (t+1) u = ‖u‖^2 := by
  induction d generalizing t u with
  | zero =>
    have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases cases t with rfl | rfl <;>
      simp [mass_zero,show (1:ZMod 2) + 1 = 0 by decide]
  | succ d ih =>
    rw [mass_cons M x hf, mass_cons M x hf (t+1), add_add_add_comm,
        ih (next_inj hf), ih (next_inj hf)]
    exact (M.pythagoras _ _ _).symm

private theorem project_joint {f : Fin (d+1) → Fin k} (hf : Function.Injective f)
    (b : Bool) (u : V) :
    M.P (f 0) (x (f 0)) b (M.joint x (f ∘ Fin.succ) u) =
      M.joint x (f ∘ Fin.succ) (M.P (f 0) (x (f 0)) b u) := by
  unfold joint
  generalize List.finRange d = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.prod_cons,LinearIsometryEquiv.coe_mul,Function.comp_apply,
        Function.comp_apply,M.PU (next_ne hf j),ih]
    rfl

private theorem joint_cons (f : Fin (d+1) → Fin k) (u : V) :
    M.joint x f u = M.U (f 0) (x (f 0)) (M.joint x (f ∘ Fin.succ) u) := by
  unfold joint
  rw [List.finRange_succ,List.map_cons,List.map_map,List.prod_cons]
  rfl

private theorem PU₀ (i : Fin k) (z : Fin n) (u : V) :
    M.P i z false (M.U i z u) = M.P i z false u := by
  rw [M.U_apply,map_sub,M.idem,
    show M.P i z false (M.P i z true u) = 0 from M.opposite _ _ false _,sub_zero]

private theorem PU₁ (i : Fin k) (z : Fin n) (u : V) :
    M.P i z true (M.U i z u) = -M.P i z true u := by
  rw [M.U_apply,map_sub,M.idem,
    show M.P i z true (M.P i z false u) = 0 from M.opposite _ _ true _,zero_sub]

private theorem split_err {f : Fin (d+1) → Fin k} (hf : Function.Injective f)
    (t : ZMod 2) (u : V) :
    let a := M.P (f 0) (x (f 0)) false u
    let b := M.P (f 0) (x (f 0)) true u
    let U := M.joint x (f ∘ Fin.succ)
    ‖M.joint x f u - phase t • u‖^2 =
      ‖U a - phase t • a‖^2 + ‖U b - phase (t+1) • b‖^2 := by
  have neg : phase (t+1) = -phase t := by
    rw [phase_add,show phase 1 = -1 by simp [phase],mul_neg_one]
  dsimp only
  rw [M.pythagoras (f 0) (x (f 0)),joint_cons,map_sub,map_sub,map_smul,map_smul,
      M.PU₀,M.PU₁,project_joint M x hf,project_joint M x hf,neg,neg_smul,sub_neg_eq_add,
      show ∀ a b : V, -a - b = -(a+b) from fun a b => by abel,norm_neg]

/-- The factor 4 comes from the two opposite eigenvalues on each losing outcome. -/
theorem mass_losing {f : Fin d → Fin k} (hf : Function.Injective f)
    (t : ZMod 2) (u : V) :
    M.mass x f (t+1) u = ‖M.joint x f u - phase t • u‖^2 / 4 := by
  induction d generalizing t u with
  | zero =>
    have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rw [M.mass_zero]
    have he : M.joint x f u = u := rfl
    rw [he]
    rcases cases t with rfl | rfl
    · simp
    · rw [show (1:ZMod 2) + 1 = 0 by decide,ite_eq_left rfl,
        show phase 1 = -1 by simp [phase], neg_one_smul, sub_neg_eq_add,
        ← two_smul ℂ u,norm_smul,Complex.norm_ofNat]
      ring
  | succ d ih =>
    rw [mass_cons M x hf,ih (next_inj hf) t,ih (next_inj hf) (t+1),split_err M x hf t]
    exact (add_div _ _ _).symm

theorem mass_winning {f : Fin d → Fin k} (hf : Function.Injective f)
    (t : ZMod 2) (u : V) :
    M.mass x f t u = ‖u‖^2 - ‖M.joint x f u - phase t • u‖^2 / 4 := by
  rw [← mass_losing M x hf,← M.normalization x hf t u,add_sub_cancel_right]

variable (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

/-- Loi de Born jointe sur toutes les réponses du jeu complet. -/
def probability (e : Fin m) (a : Fin k → Bool) : ℝ :=
  ‖((List.finRange k).map (fun i => M.P i (q i e) (a i))).prod M.ξ‖^2

theorem probability_nonneg (e : Fin m) (a : Fin k → Bool) :
    0 ≤ M.probability q e a := sq_nonneg _

theorem probability_total (e : Fin m) : ∑ a, M.probability q e a = 1 := by
  let y (i) := q i e
  have E := M.normalization y Function.injective_id 0 M.ξ
  rw [M.unit,one_pow,zero_add,mass,mass,← Finset.sum_add_distrib] at E
  refine Eq.trans (Finset.sum_congr rfl ?_) E
  intro a _
  have cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases cases (parity a) with h | h <;> simp only [h,ite_true,zero_ne_one,one_ne_zero,
    ite_false,add_zero,zero_add] <;> rfl

/-- Somme des probabilités des réponses dont la parité est correcte. -/
def clause (e : Fin m) : ℝ :=
  ∑ a : Fin k → Bool, if parity a = t e then M.probability q e a else 0

def win : ℝ := ∑ e, p e * M.clause q t e

theorem clause_eq (e : Fin m) :
    M.clause q t e = 1 - (M.toPlay.err q t e)^2 / 4 := by
  have h := mass_winning M (fun i => q i e) Function.injective_id (t e) M.ξ
  rw [M.unit,one_pow] at h
  exact h

theorem perfect_iff (e : Fin m) :
    M.clause q t e = 1 ↔ M.toPlay.joint q e M.ξ = phase (t e) • M.ξ := by
  rw [clause_eq]
  have z : M.toPlay.err q t e = 0 ↔
      M.toPlay.joint q e M.ξ = phase (t e) • M.ξ :=
    norm_eq_zero.trans sub_eq_zero
  rw [← z]
  constructor
  · intro h
    nlinarith
  · intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero]

theorem win_eq (hp : Law p) : M.win q t p = M.toPlay.win q t p := by
  unfold win Play.win Play.loss
  simp_rw [clause_eq, mul_sub, mul_one, ← mul_div_assoc]
  rw [Finset.sum_sub_distrib,hp.2]

#print axioms XG.Binary.PVM.win_eq
#print axioms XG.Binary.PVM.perfect_iff

end PVM
end
end XG.Binary
