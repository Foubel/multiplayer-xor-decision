import SizeExtractCore

/-!
Numerical interpretation of the returned lists. Only integers are
needed to encode the state amplitudes, the common squared normalization
factor and the local permutation and measurement matrices.
-/

namespace XG.Size
open Wire

def amplitude (w : Model) (v : Vec) : ℤ :=
  match ink w.2.2 v with
  | none => 0
  | some false => 1
  | some true => -1

def mass (r : Raw) (w : Model) : ℕ :=
  ∑ x : Fin r.1 → Fin w.1, (amplitude w (Wire.vec x)).natAbs

def permEntry (w : Model) (i x a b : ℕ) : ℤ :=
  if sw w.2.1 i x a = b then 1 else 0

def projectEntry (w : Model) (i x : ℕ) (u : Bool) (a b : ℕ) : ℤ :=
  (if a = b then 1 else 0) + (if u then -permEntry w i x a b else permEntry w i x a b)

theorem extract_sound {r : Raw} {w : Model} (hw : extract r = some w) :
    OK r ∧ w.1 ≤ dim r.1 r.2.1 ∧ Positive r w := by
  rw [extract_eq] at hw
  exact produce_sound hw

theorem extract_minimal {r : Raw} {w : Model} (hw : extract r = some w) (h : OK r) {d : ℕ}
    (hd : Witness (table r h) (target r) d) : w.1 ≤ d := by
  rw [extract_eq] at hw
  exact produce_minimal hw h hd

noncomputable section
namespace Realize

variable (r : Raw) (w : Model)

def rawState : Space r.1 w.1 := Tensor.vec (inkAt w.2.2)

theorem raw_apply (a : BasisIdx r.1 w.1) :
    rawState r w a = (amplitude w (Wire.vec a) : ℂ) := by
  change Tensor.amp ((ink w.2.2 (Wire.vec a)).map fromBit) = _
  unfold amplitude
  rcases e : ink w.2.2 (Wire.vec a) with _ | (_|_) <;> simp [Tensor.amp,fromBit,phase]

theorem mass_sq : ‖rawState r w‖^2 = (mass r w : ℝ) := by
  unfold mass
  rw [PiLp.norm_sq_eq_of_L2, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [raw_apply]
  unfold amplitude
  rcases e : ink w.2.2 (Wire.vec a) with _ | (_|_) <;> simp

theorem norm_eq : ‖rawState r w‖ = Real.sqrt (mass r w : ℝ) := by
  rw [← mass_sq, Real.sqrt_sq (norm_nonneg _)]

theorem state_ne (h : OK r) (hp : Positive r w) : rawState r w ≠ 0 :=
  Tensor.vec_ne _ (ink_marked r h w hp).1

theorem mass_pos (h : OK r) (hp : Positive r w) : 0 < mass r w := by
  have hh : (0 : ℝ) < mass r w := by
    rw [← mass_sq]
    exact pow_pos (norm_pos_iff.mpr (state_ne r w h hp)) _
  exact_mod_cast hh

def state : Space r.1 w.1 := (Real.sqrt (mass r w : ℝ) : ℂ)⁻¹ • rawState r w

theorem state_apply (a : BasisIdx r.1 w.1) :
    state r w a = (amplitude w (Wire.vec a) : ℂ) / (Real.sqrt (mass r w : ℝ) : ℂ) := by
  change (Real.sqrt (mass r w : ℝ) : ℂ)⁻¹ * rawState r w a = _
  rw [raw_apply,div_eq_mul_inv,mul_comm]

theorem state_unit (h : OK r) (hp : Positive r w) : ‖state r w‖ = 1 := by
  rw [state,← norm_eq,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (state_ne r w h hp))]

def play (h : OK r) (hp : Positive r w) : Play r.1 r.2.2.1 (Space r.1 w.1) :=
  Tensor.fromUnit (switches r w hp) (switches_invol r w hp) (state r w) (state_unit r w h hp)

theorem joint (h : OK r) (hp : Positive r w) (e : Fin r.2.1) :
    (play r w h hp).joint (table r h) e (state r w) =
      phase (target r e) • state r w := by
  let s := switches r w hp
  let hs := switches_invol r w hp
  change ((List.finRange r.1).map fun i => Tensor.U s hs i (table r h i e)).prod
    (state r w) = _
  rw [state,map_smul,smul_comm (phase (target r e))]
  apply congrArg (fun v : Space r.1 w.1 => (Real.sqrt (mass r w : ℝ) : ℂ)⁻¹ • v)
  ext a
  rw [Tensor.product_apply _ _ _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, ite_true]
  change Tensor.amp (inkAt w.2.2 (fun i => switches r w hp i (table r h i e) (a i))) =
    phase (target r e) * Tensor.amp (inkAt w.2.2 a)
  rw [(ink_marked r h w hp).2, Tensor.amp_shift]

end Realize
end
end XG.Size

