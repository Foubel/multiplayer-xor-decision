import CycDef
import CostLiftStep
import CostShift

/-! Integer representatives of a cyclic score on a truncated subgroup.
The ambient polynomial is rational, of degree at most s. Its construction
only enters the proof that the computational Gram test is necessary. -/
namespace XG.Cyclic
noncomputable section
open XG.Aug XG.FinDet RightDiff XG.RatPoly.Lift

namespace Extend
variable {r : ℕ}

variable {k m n : ℕ} (q : Table k m n) (t : Targets m r) (s : ℕ)

def Represents (D : Words m → Prop) : Prop :=
  ∃ P : Ambient k n → ℚ, Van (s+1) P ∧ ∀ w, D w →
    ∃ z : ℤ, P (rho q w) = (z : ℚ) ∧ (z : ZMod r) = (score t w).toAdd

def rep (w : Words m) : ℤ := ZMod.cast (score t w).toAdd

theorem rep_cast (w : Words m) : (rep t w : ZMod r) = (score t w).toAdd :=
  ZMod.intCast_zmod_cast _

theorem rep_correct (w y : Words m) (a z : ℤ)
    (hz : (z : ZMod r) = (score t (w * y⁻¹ ^ a)).toAdd) :
    ((z + a * rep t y : ℤ) : ZMod r) = (score t w).toAdd := by
  rw [Int.cast_add, Int.cast_mul, rep_cast, hz, map_mul, map_zpow, map_inv,
    toAdd_mul, toAdd_zpow, toAdd_inv, zsmul_eq_mul, mul_neg, add_assoc,
    neg_add_cancel, add_zero]

variable {q t s} {I : Type} {j : ℕ} (b : Module.Basis I ℤ (Layers q j))

theorem face_insert [DecidableEq I] (hj : 0 < j) (hs : j ≤ s) (i : I) (S : Finset I)
    (h : Represents q t s (face b S)) :
    Represents q t s (face b (insert i S)) := by
  obtain ⟨P,hP,hval⟩ := h
  obtain ⟨L,hL,hcoord⟩ := coord_van q j (b.coord i)
  obtain ⟨y,hy,ey⟩ := basis_word b i
  have hdir := rho_delta q j ((stage q j).inv_mem hy)
  obtain ⟨Q,hQ,hshift⟩ := RatPoly.shift hj hP hL hdir
  refine ⟨Q + (fun g => L g * rep t y), plus hQ (van_scale s hs hL _), ?_⟩
  rintro w ⟨hw,hw'⟩
  let a := b.coord i (vec q j w hw)
  obtain ⟨z,hz,hrep⟩ := hval _ (face_remove b hy ey hw hw')
  refine ⟨z + a * rep t y, ?_, rep_correct t w y a z hrep⟩
  rw [Pi.add_apply, hshift _ a (hcoord w hw), ← map_zpow, ← map_mul, hz,
    Int.cast_add, Int.cast_mul]
  rw [hcoord w hw]


variable {k m n : ℕ} (q : Table k m n) (t : Targets m r) (s : ℕ)

theorem descend (j : ℕ) (hj : 0 < j) (hs : j ≤ s)
    (h : Represents q t s (fun w => w ∈ stage q (j+1))) :
    Represents q t s (fun w => w ∈ stage q j) := by
  classical
  have := finite_layers q j
  have := free_layers q j
  let I := Module.Free.ChooseBasisIndex ℤ (Layers q j)
  let b := Module.Free.chooseBasis ℤ (Layers q j)
  have extend : ∀ S : Finset I, Represents q t s (face b S) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨P,hP,hval⟩ := h
      exact ⟨P,hP,fun w hw => hval w (face_empty b hw)⟩
    | @insert i S _ ih => exact face_insert b hj hs i S ih
  obtain ⟨P,hP,hval⟩ := extend Finset.univ
  exact ⟨P,hP,fun w hw => hval w (face_univ b hw)⟩

theorem to_first (j : ℕ) (hj : j ≤ s)
    (h : Represents q t s (fun w => w ∈ stage q (j+1))) :
    Represents q t s (fun w => w ∈ stage q 1) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    exact ih (Nat.le_of_succ_le hj) (descend q t s (j+1) (Nat.succ_pos _) hj h)

theorem start (ht : Truncated q t (s+1)) :
    Represents q t s (fun w => w ∈ stage q (s+1)) := by
  refine ⟨0, vanZero _, ?_⟩
  intro w hw
  have h := ht w fun i => (delta_deep (Nat.succ_pos _)).mp ((mem_stage q _).mp hw i)
  refine ⟨0, by simp, ?_⟩
  rw [h, Int.cast_zero]
  rfl

end Extend

open Extend
variable {r : ℕ}

/-- Une seule fonction de degré au plus s sur le produit des groupes
libres prend des valeurs entières sur les lectures de tous les mots et
relève leur score modulo r. -/
theorem lift_sign {k m n : ℕ} (q : Table k m n) (t : Targets m r) (s : ℕ)
    (ht : Truncated q t (s+1)) :
    ∃ P : (Fin k → FreeGroup (Fin n)) → ℚ, RightDiff.Van (s+1) P ∧
      ∀ w : FreeGroup (Fin m), ∃ z : ℤ,
        P (fun i => FreeGroup.map (q i) w) = (z : ℚ) ∧ (z : ZMod r) = (score t w).toAdd := by
  obtain ⟨P,hP,hval⟩ := to_first q t s s le_rfl (start q t s ht)
  exact ⟨P,hP,fun w => hval w ((mem_stage q 1).mpr fun _ => diff_mem_fil _)⟩

end
end XG.Cyclic
