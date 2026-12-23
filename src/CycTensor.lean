import CycClockValid
import CycPlay
import Tensor

/-! The local permutation acts on coordinates by pullback. This
convention makes the joint eigenvalue root(t e) with positive sign. -/
namespace XG.Cyclic
noncomputable section

variable {k m n d r : ℕ}

namespace Permutation
open XG.Tensor (applyAt apply_swap)

variable (s : Switch k n d)

theorem iterate_applyAt (i : Fin k) (x : Fin n) (l : ℕ) (a : BasisIdx k d) :
    (applyAt s i x)^[l] a = Function.update a i ((s i x)^[l] (a i)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp [applyAt]

theorem period_at (hs : Period r s) (i : Fin k) (x : Fin n) (a : BasisIdx k d) :
    (applyAt s i x)^[r] a = a := by
  rw [iterate_applyAt, hs]
  simp

variable [NeZero r]

/-- Pullback by the forward step, using the inverse equivalence
in the reindexing construction. -/
def U (hs : Period r s) (i : Fin k) (x : Fin n) : Space k d ≃ₗᵢ[ℂ] Space k d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (periodPerm r (applyAt s i x) (period_at s hs i x)).symm

variable (hs : Period r s)

theorem U_apply (i : Fin k) (x : Fin n) (v : Space k d) (a : BasisIdx k d) :
    U s hs i x v a = v (applyAt s i x a) := rfl

theorem U_pow_apply (i : Fin k) (x : Fin n) (l : ℕ) (v : Space k d) (a : BasisIdx k d) :
    (U s hs i x ^ l) v a = v ((applyAt s i x)^[l] a) := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply,
      U_apply, ih, Function.iterate_succ_apply]

theorem U_power (i : Fin k) (x : Fin n) : (U s hs i x)^r = 1 := by
  apply LinearIsometryEquiv.ext
  intro v
  ext a
  rw [U_pow_apply, period_at s hs]
  rfl

theorem U_cross (i j : Fin k) (h : i ≠ j) (x y : Fin n) :
    Commute (U s hs i x) (U s hs j y) := by
  apply LinearIsometryEquiv.ext
  intro v
  ext a
  change v (applyAt s j y (applyAt s i x a)) = v (applyAt s i x (applyAt s j y a))
  rw [apply_swap s h]

def fromUnit (hs : Period r s) (v : Space k d) (hv : ‖v‖ = 1) : Play k n r (Space k d) :=
  ⟨v,hv,U s hs,U_power s hs,U_cross s hs⟩

theorem is_local (v : Space k d) (hv : ‖v‖ = 1) : Local (fromUnit s hs v hv) := by
  intro i x
  refine ⟨fun a b => if s i x a = b then 1 else 0, ?_⟩
  intro u a
  change u (applyAt s i x a) = _
  simp [ite_mul,applyAt]

theorem product_apply (q : Table k m n) (e : Fin m) (l : List (Fin k)) (hl : l.Nodup)
    (v : Space k d) (a : BasisIdx k d) :
    ((l.map fun i => U s hs i (q i e)).prod) v a =
    v (fun j => if j ∈ l then s j (q j e) (a j) else a j) := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      U_apply, ih hl.2]
    apply congrArg (fun x : BasisIdx k d => v x)
    funext j
    by_cases h : j = i
    · subst j; simp [applyAt,hl.1]
    simp [applyAt,h]

def amp : Option (ZMod r) → ℂ
  | none => 0
  | some a => root a

theorem amp_shift (u : Option (ZMod r)) (t : ZMod r) :
    amp (u.map (fun b => t+b)) = root t * amp u := by
  cases u with
  | none => exact (mul_zero _).symm
  | some x => exact AddChar.map_add_eq_mul ZMod.stdAddChar t x

def vec (c : Mark k d r) : Space k d := WithLp.toLp 2 (fun a => amp (c a))

theorem vec_ne (c : Mark k d r) (hc : ∃ a, c a ≠ none) : vec c ≠ 0 := by
  obtain ⟨a,ha⟩ := hc
  intro h
  have he : amp (c a) = 0 := congrArg (fun v : Space k d => v a) h
  cases h' : c a with
  | none => exact ha h'
  | some b =>
    rw [h', amp] at he
    have hn : ‖root b‖ = 1 := Circle.norm_coe _
    rw [he, norm_zero] at hn
    exact zero_ne_one hn

end Permutation

open Permutation

theorem witness_tensor [NeZero r] (q : Table k m n) (t : Targets m r)
    {d : ℕ} (h : Witness q t d) : AtDim q t d := by
  obtain ⟨hd,s,hs,c,hc⟩ := h
  let v := vec c
  have hv : v ≠ 0 := vec_ne c hc.1
  let z : ℂ := (↑‖v‖)⁻¹
  have hunit : ‖z • v‖ = 1 := by
    unfold z
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨hd,fromUnit s hs _ hunit,is_local s hs _ hunit, ?_⟩
  intro e
  change ((List.finRange k).map fun i => U s hs i (q i e)).prod (z • v) =
    root (t e) • z • v
  rw [map_smul, smul_comm (root (t e))]
  apply congrArg (fun w : Space k d => z • w)
  ext a
  rw [product_apply _ _ _ _ _ (List.nodup_finRange k)]
  simp only [List.mem_finRange, ite_true]
  change amp (c (fun i => s i (q i e) (a i))) = root (t e) * amp (c a)
  rw [hc.2, amp_shift]

#print axioms witness_tensor

end
end XG.Cyclic
