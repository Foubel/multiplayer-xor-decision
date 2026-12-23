/-
Adapted from Bits/Reduction.lean, Xor4/Eliminate.lean and
Xor4/ModRows.lean of Deciding perfect four-player XOR games,
Fouad Belhia (2026), Apache License 2.0. See LICENSE and NOTICE.
Modified for XorGeneral to use a single general dense modular system.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.List.FinRange

namespace Bits.Reduction

variable {V : Type} [AddCommGroup V]

def lattice (L : List V) : AddSubgroup V := AddSubgroup.closure {x | x ∈ L}

theorem mem_lat {L : List V} {x : V} (hx : x ∈ L) : x ∈ lattice L :=
  AddSubgroup.subset_closure (k := {x | x ∈ L}) hx

theorem lattice_le {L : List V} {P : AddSubgroup V} :
    lattice L ≤ P ↔ ∀ x ∈ L, x ∈ P := AddSubgroup.closure_le P

abbrev Vec (m n : ℕ) := Fin n → ZMod m

abbrev Solver (m : ℕ) :=
  {n : ℕ} → List (Vec m n →+ ZMod m) → List (Vec m n) → List (Vec m n)

variable {m n : ℕ}

def Correct (K : Solver m) : Prop :=
  ∀ {n : ℕ} (R : List (Vec m n →+ ZMod m)) (L : List (Vec m n)) (x : Vec m n),
    x ∈ lattice (K R L) ↔ x ∈ lattice L ∧ ∀ f ∈ R, f x = 0

def row (v : Vec m n) : Vec m n →+ ZMod m where
  toFun x := ∑ e, x e * v e
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

def unit (m : ℕ) (a : Fin n) : Vec m n := fun e => if e = a then 1 else 0

def units (m n : ℕ) : List (Vec m n) := (List.finRange n).map (unit m)

theorem length_units (m n : ℕ) : (units m n).length = n := by simp [units]

private theorem residue_smul_mem [NeZero m] {V : Type} [AddCommGroup V] [Module (ZMod m) V]
    {P : AddSubgroup V} {v : V} (hv : v ∈ P) (a : ZMod m) : a • v ∈ P := by
  simpa only [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_zmod_val] using P.nsmul_mem hv a.val

theorem mem_units [NeZero m] (x : Vec m n) : x ∈ lattice (units m n) := by
  have he : x = ∑ e, x e • unit m e := by
    funext j
    simp [Finset.sum_apply, unit, smul_eq_mul, mul_ite]
  rw [he]
  exact (lattice _).sum_mem fun e _ =>
    residue_smul_mem (mem_lat (List.mem_map.mpr ⟨e, List.mem_finRange _, rfl⟩)) _

variable [NeZero m]

/-- A relation on a positive divisor d of m holds modulo m precisely for
integer coefficients divisible by m/d. -/
theorem period_iff {d : ℕ} (hd : d ∣ m) (z : ℤ) :
    z • (d : ZMod m) = 0 ↔ ((m / d : ℕ) : ℤ) ∣ z := by
  have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos m)
  have e : z • (d : ZMod m) = ((z * (d : ℤ) : ℤ) : ZMod m) := by
    rw [zsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  rw [e,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp.ne') ?_⟩
    rw [hu,mul_right_comm _ u,← Nat.cast_mul,Nat.div_mul_cancel hd]
  · rintro ⟨u,rfl⟩
    rw [mul_right_comm _ u,← Nat.cast_mul,Nat.div_mul_cancel hd]
    exact dvd_mul_right _ _

end Bits.Reduction
