import CycSearchFormat
import CycPvmFactors

/-! Interpretation of the finite residues as phase labels and a
normalization by the square root of the number of marked vectors. -/
namespace XG.Cyclic.Code
open Wire (vec)

variable (a : Raw) (w : Model)

def mass : ℕ :=
  ∑ x : Fin a.1 → Fin w.1, (value w.2.2 (vec x)).isSome.toNat

/-- The sparse list displayed by the command-line interface, including
points bearing phase zero. Its length is the squared norm used below. -/
def marks : List (Wire.Vec × ℕ) :=
  (Wire.tuples w.1 a.1).filterMap fun v => (ink a w.2.2 v).map fun z => (v,z)

theorem marks_length : (marks a w).length = mass a w := by
  let f (v : Wire.Vec) := (value w.2.2 v).isSome.toNat
  have he (l : List Wire.Vec) :
      (l.filterMap fun v => (ink a w.2.2 v).map fun z => (v,z)).length =
        (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      rw [List.filterMap_cons,List.map_cons,List.sum_cons,← ih]
      cases hv : value w.2.2 v <;> simp [ink,f,hv,Nat.add_comm]
  rw [marks,he,← List.sum_toFinset f (Size.Enum.tuples_nodup _ _),mass]
  symm
  refine Finset.sum_bij (fun x _ => vec x)
    (fun x _ => List.mem_toFinset.mpr (Wire.vec_in x))
    (fun _ _ _ _ e => Wire.vec_injective e) ?_ (fun _ _ => rfl)
  intro v hv
  obtain ⟨x,hx⟩ := Wire.in_vec (List.mem_toFinset.mp hv)
  exact ⟨x,Finset.mem_univ _,hx⟩

namespace Realize
noncomputable section

variable [NeZero (modulus a)]

def rawState : Space a.1 w.1 := Permutation.vec (r := modulus a) (inkAt w.2.2)

theorem raw_apply (b : BasisIdx a.1 w.1) :
    rawState a w b = Permutation.amp (inkAt (r := modulus a) w.2.2 b) := rfl

theorem mass_sq : ‖rawState a w‖^2 = (mass a w : ℝ) := by
  unfold mass
  rw [PiLp.norm_sq_eq_of_L2, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [raw_apply,inkAt]
  cases value w.2.2 (vec b) <;> simp [Permutation.amp]

theorem norm_eq : ‖rawState a w‖ = Real.sqrt (mass a w : ℝ) := by
  rw [← mass_sq, Real.sqrt_sq (norm_nonneg _)]

theorem state_ne (h : OK a) (hp : Positive a w) : rawState a w ≠ 0 :=
  Permutation.vec_ne _ (ink_marked a h w hp).1

theorem mass_pos (h : OK a) (hp : Positive a w) : 0 < mass a w := by
  have hh : (0 : ℝ) < mass a w := by
    rw [← mass_sq]
    exact pow_pos (norm_pos_iff.mpr (state_ne a w h hp)) _
  exact_mod_cast hh

def state : Space a.1 w.1 := (Real.sqrt (mass a w : ℝ) : ℂ)⁻¹ • rawState a w

theorem state_apply (b : BasisIdx a.1 w.1) :
    state a w b = Permutation.amp (inkAt (r := modulus a) w.2.2 b) / (Real.sqrt (mass a w : ℝ) : ℂ) := by
  change (Real.sqrt (mass a w : ℝ) : ℂ)⁻¹ * rawState a w b = _
  rw [raw_apply,div_eq_mul_inv,mul_comm]

theorem state_unit (h : OK a) (hp : Positive a w) : ‖state a w‖ = 1 := by
  rw [state,← norm_eq,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (state_ne a w h hp))]

def play (h : OK a) (hp : Positive a w) : Play a.1 a.2.2.1 (modulus a) (Space a.1 w.1) :=
  Permutation.fromUnit (switches a w hp) (switches_period a w hp) (state a w) (state_unit a w h hp)

theorem joint (h : OK a) (hp : Positive a w) (e : Fin a.2.1) :
    (play a w h hp).joint (table a h) e (state a w) =
      root (target a e) • state a w := by
  let s := switches a w hp
  let hs := switches_period a w hp
  change ((List.finRange a.1).map fun i => Permutation.U s hs i (table a h i e)).prod
    (state a w) = _
  rw [state,map_smul,smul_comm (root (target a e))]
  apply congrArg (fun v : Space a.1 w.1 => (Real.sqrt (mass a w : ℝ) : ℂ)⁻¹ • v)
  ext b
  rw [Permutation.product_apply _ _ _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, ite_true]
  change Permutation.amp (inkAt (r := modulus a) w.2.2 (fun i => switches a w hp i (table a h i e) (b i))) =
    root (target a e) * Permutation.amp (inkAt (r := modulus a) w.2.2 b)
  rw [(ink_marked a h w hp).2, Permutation.amp_shift]

end
end Realize
end XG.Cyclic.Code
