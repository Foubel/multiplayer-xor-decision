import SizeExtractState

/-!
The local matrices are specified entry by entry. Their tensor actions
agree with the original switch actions, so their two-outcome projectors
give an explicit perfect finite-dimensional strategy.
-/

namespace XG.Size.Realize
open Wire Binary.Factor
noncomputable section

variable (r : Raw) (w : Model)

def permutation (hp : Positive r w) (i : Fin r.1) (x : Fin r.2.2.1) : Equiv.Perm (Fin w.1) :=
  ⟨switches r w hp i x, switches r w hp i x,
    switches_invol r w hp i x, switches_invol r w hp i x⟩

theorem permutation_invol (hp : Positive r w) (i : Fin r.1) (x : Fin r.2.2.1) :
    Function.Involutive (permutation r w hp i x) := switches_invol r w hp i x

def transfer (i : Fin r.1) (x : Fin r.2.2.1) : Mat w.1 :=
  Matrix.of fun a b => (permEntry w i x a b : ℂ)

theorem transfer_apply (hp : Positive r w) (i : Fin r.1) (x : Fin r.2.2.1) (a b : Fin w.1) :
    transfer r w i x a b = if permutation r w hp i x a = b then 1 else 0 := by
  change (permEntry w i x a b : ℂ) = if switches r w hp i x a = b then 1 else 0
  simp [permEntry,switches,Fin.ext_iff]

theorem transfer_action (hp : Positive r w) (i : Fin r.1) (x : Fin r.2.2.1)
    (v : Space r.1 w.1) :
    act (d := fun _ => w.1) i (transfer r w i x) v =
      Tensor.U (switches r w hp) (switches_invol r w hp) i x v := by
  ext a
  simp [act_apply,transfer_apply r w hp,Tensor.U_apply,Tensor.applyAt,ite_mul]
  rfl

def projector (i : Fin r.1) (x : Fin r.2.2.1) (u : Bool) : Mat w.1 :=
  (2 : ℂ)⁻¹ • (if u then (1 : Mat w.1) - transfer r w i x else 1 + transfer r w i x)

theorem projector_apply (i : Fin r.1) (x : Fin r.2.2.1) (u : Bool) (a b : Fin w.1) :
    projector r w i x u a b = (projectEntry w i x u a b : ℂ) / 2 := by
  cases u <;> simp [projector,projectEntry,transfer,Matrix.one_apply,Fin.ext_iff,
    div_eq_mul_inv,sub_eq_add_neg,mul_comm]

private theorem action_smul {k : ℕ} {d : Fin k → ℕ} (i : Fin k)
    (c : ℂ) (A : Mat (d i)) (v : Hilbert d) :
    act i (c • A) v = c • act i A v := by
  ext a
  change act i (c • A) v a = c * act i A v a
  simp only [act_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

private theorem action_sub {k : ℕ} {d : Fin k → ℕ} (i : Fin k)
    (A B : Mat (d i)) (v : Hilbert d) :
    act i (A-B) v = act i A v - act i B v := by
  ext a
  change act i (A-B) v a = act i A v a - act i B v a
  simp only [act_apply,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem projector_action (h : OK r) (hp : Positive r w) (i : Fin r.1) (x : Fin r.2.2.1)
    (u : Bool) :
    act (d := fun _ => w.1) i (projector r w i x u) =
      (Binary.ofPlay (play r w h hp)).P i x u := by
  apply ContinuousLinearMap.ext
  intro v
  cases u
  · rw [projector, ite_eq_right (by decide : false ≠ true), action_smul,act_add,act_one,
      transfer_action r w hp]
    rfl
  · rw [projector, ite_eq_left rfl, action_smul,action_sub,act_one,transfer_action r w hp]
    rfl

def measurement (h : OK r) (hp : Positive r w) (i : Fin r.1) (x : Fin r.2.2.1) :
    Measurement w.1 := by
  have inj := act_injective (d := fun _ => w.1) i ⟨fun _ => ⟨0,hp.1⟩⟩
  have he := projector_action r w h hp i x
  refine ⟨projector r w i x,?_,?_,?_⟩
  · apply inj
    apply ContinuousLinearMap.ext
    intro v
    rw [act_add,he,he,Binary.PVM.total,act_one]
  · intro u
    apply inj
    apply ContinuousLinearMap.ext
    intro v
    rw [act_mul,he,Binary.PVM.idem]
  · intro u
    apply inj
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro y
    rw [← act_adjoint,he,Binary.PVM.adjoint]

def strategy (h : OK r) (hp : Positive r w) :
    Strategy r.1 r.2.2.1 (fun _ => w.1) :=
  ⟨state r w,state_unit r w h hp,measurement r w h hp⟩

theorem strategy_eq (h : OK r) (hp : Positive r w) :
    (strategy r w h hp).toPVM = Binary.ofPlay (play r w h hp) :=
  Binary.PVM.ext rfl (funext fun i => funext fun x => funext (projector_action r w h hp i x))

theorem perfect (h : OK r) (hp : Positive r w) (j : Fin r.2.1) :
    (strategy r w h hp).clause (table r h) (target r) j = 1 := by
  rw [Strategy.clause_eq,strategy_eq,Binary.PVM.perfect_iff,Binary.toPlay_ofPlay]
  exact joint r w h hp j

theorem win (h : OK r) (hp : Positive r w) (p : Fin r.2.1 → ℝ) (hp₁ : ∑ j, p j = 1) :
    (strategy r w h hp).win (table r h) (target r) p = 1 := by
  simp only [Strategy.win,perfect,mul_one,hp₁]

end
end XG.Size.Realize

