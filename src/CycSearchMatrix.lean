import CycSearchState
import CycSearchPhase

/-! Recovering exact local matrices from a returned switch table.
A projector entry is a symbolic sum of phases divided by r. -/
namespace XG.Cyclic.Code

open Wire (sw vec)
variable (a : Raw) (w : Model) [NeZero (modulus a)]

def projectEntry (i x : ℕ) (u : ZMod (modulus a)) (b c : ℕ) : Phase (modulus a) :=
  ∑ z : ZMod (modulus a), if turns w.2.1 i x b z.val = c then Phase.monomial (z * -u) else 0

def amplitude (b : BasisIdx a.1 w.1) : Phase (modulus a) := Phase.amp (inkAt w.2.2 b)

namespace Realize
open Binary.Factor (Mat act act_apply act_injective)
open Factor (inflate inflate_smul Strategy)
noncomputable section

theorem amplitude_eq (b : BasisIdx a.1 w.1) :
    Phase.eval (amplitude a w b) = Permutation.amp (inkAt (r := modulus a) w.2.2 b) := by
  unfold amplitude
  cases inkAt (r := modulus a) w.2.2 b <;> simp [Phase.amp,Permutation.amp]

def transfer (i : Fin a.1) (x : Fin a.2.2.1) : Mat w.1 :=
  Matrix.of fun b c => if sw w.2.1 i x b = c.val then 1 else 0

omit [NeZero (modulus a)] in
theorem transfer_apply (hp : Positive a w) (i : Fin a.1) (x : Fin a.2.2.1) (b c : Fin w.1) :
    transfer a w i x b c = if switches a w hp i x b = c then 1 else 0 := by
  simp [transfer,switches,Fin.ext_iff]

theorem transfer_action (hp : Positive a w) (i : Fin a.1) (x : Fin a.2.2.1) :
    inflate (fun _ => w.1) i (transfer a w i x) =
      asOp (Permutation.U (switches a w hp) (switches_period a w hp) i x) := by
  apply ContinuousLinearMap.ext
  intro v
  ext b
  change act (d := fun _ => w.1) i (transfer a w i x) v b = _
  simp [act_apply,transfer_apply a w hp,Permutation.U_apply,Tensor.applyAt,ite_mul]

omit [NeZero (modulus a)] in
theorem transfer_pow (hp : Positive a w) (i : Fin a.1) (x : Fin a.2.2.1) (z : ℕ)
    (b c : Fin w.1) :
    (transfer a w i x ^ z) b c =
      if (switches a w hp i x)^[z] b = c then 1 else 0 := by
  induction z generalizing b with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    by_cases h : b = c <;> simp [h]
  | succ z ih =>
    rw [pow_succ', Matrix.mul_apply]
    rw [Finset.sum_eq_single (switches a w hp i x b)]
    · rw [transfer_apply a w hp,ite_eq_left rfl,one_mul,ih,Function.iterate_succ_apply]
    · intro z _ h
      rw [transfer_apply a w hp,ite_eq_right (Ne.symm h),zero_mul]
    · simp

def projector (i : Fin a.1) (x : Fin a.2.2.1) (u : ZMod (modulus a)) : Mat w.1 :=
  (modulus a : ℂ)⁻¹ • ∑ z : ZMod (modulus a),
    root (z * -u) • transfer a w i x ^ z.val

theorem projector_apply (hp : Positive a w) (i : Fin a.1) (x : Fin a.2.2.1)
    (u : ZMod (modulus a)) (b c : Fin w.1) :
    projector a w i x u b c = Phase.eval (projectEntry a w i x u b c) / (modulus a : ℂ) := by
  rw [projector, projectEntry, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    Phase.eval_sum, div_eq_mul_inv, mul_comm]
  apply congrArg (· * (modulus a : ℂ)⁻¹)
  apply Finset.sum_congr rfl
  intro z _
  have he := turns_val a (s := w.2.1) (f := switches a w hp)
    (fun _ _ _ => rfl) i x b z.val
  rw [he,Matrix.smul_apply,smul_eq_mul,transfer_pow a w hp]
  by_cases h : (switches a w hp i x)^[z.val] b = c
  · simp [h]
  · simp [h,← Fin.ext_iff]

theorem projector_action (h : OK a) (hp : Positive a w) (i : Fin a.1) (x : Fin a.2.2.1)
    (u : ZMod (modulus a)) :
    inflate (fun _ => w.1) i (projector a w i x u) =
      (PVM.ofPlay (play a w h hp)).P i x u := by
  change _ = Fourier.cut
    (Permutation.U (switches a w hp) (switches_period a w hp) i x) u
  simp only [projector,inflate_smul,map_sum,map_pow,transfer_action a w hp,Fourier.cut]

def measurement (h : OK a) (hp : Positive a w) (i : Fin a.1) (x : Fin a.2.2.1) :
    Factor.Measurement w.1 (modulus a) := by
  let d : Fin a.1 → ℕ := fun _ => w.1
  have inj : Function.Injective (inflate d i) := act_injective i ⟨fun _ => ⟨0,hp.1⟩⟩
  let M := PVM.ofPlay (play a w h hp)
  have he (u) : inflate d i (projector a w i x u) = M.P i x u := projector_action a w h hp i x u
  refine ⟨projector a w i x,?_,?_,?_⟩
  · apply inj
    simp only [map_sum,he,(M.pvm i x).unit,map_one]
  · intro u v
    apply inj
    rw [map_mul,he,he,(M.pvm i x).pair]
    split <;> simp [he]
  · intro u
    apply inj
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro y
    have H : inner ℂ (inflate d i (projector a w i x u) y) v =
        inner ℂ y (inflate d i (projector a w i x u).conjTranspose v) :=
      Binary.Factor.act_adjoint (d := d) i (projector a w i x u) y v
    rw [← H,he,(M.pvm i x).adj]

def strategy (h : OK a) (hp : Positive a w) :
    Strategy a.1 a.2.2.1 (modulus a) (fun _ => w.1) :=
  ⟨state a w,state_unit a w h hp,measurement a w h hp⟩

theorem strategy_eq (h : OK a) (hp : Positive a w) :
    (strategy a w h hp).toPVM = PVM.ofPlay (play a w h hp) :=
  PVM.ext rfl (funext fun i => funext fun x => funext (projector_action a w h hp i x))

/-- The spectral sum with positive exponent recovers the original local
permutation matrix, including when its order strictly divides r. -/
theorem spectral (h : OK a) (hp : Positive a w) (i : Fin a.1) (x : Fin a.2.2.1) :
    (∑ u, root u • ((strategy a w h hp).measure i x).P u) = transfer a w i x := by
  have inj : Function.Injective (inflate (fun _ => w.1) i) :=
    act_injective i ⟨fun _ => ⟨0,hp.1⟩⟩
  apply inj
  change inflate (fun _ => w.1) i (∑ u, root u • projector a w i x u) = _
  simp only [map_sum,inflate_smul,projector_action a w h hp,transfer_action a w hp]
  exact Fourier.recover _ ((play a w h hp).power i x)

theorem perfect (h : OK a) (hp : Positive a w) (j : Fin a.2.1) :
    (strategy a w h hp).clause (table a h) (target a) j = 1 := by
  rw [Strategy.clause_eq,strategy_eq,PVM.clause_ofPlay]
  exact joint a w h hp j

theorem win (h : OK a) (hp : Positive a w) (p : Fin a.2.1 → ℝ) (hp₁ : ∑ j, p j = 1) :
    (strategy a w h hp).win (table a h) (target a) p = 1 := by
  simp only [Strategy.win,perfect,mul_one,hp₁]

end
end Realize
end XG.Cyclic.Code
