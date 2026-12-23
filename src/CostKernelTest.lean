import CostKernelRows
import Mathlib.Data.List.OfFn

/- A square system over Z/(2^b), with a binary linear form on its kernel.
   Each input column is read as one equation on the unknown row vector. -/
namespace Bits.Kernel
open Reduction

variable {N b : ℕ}

def equations (b : ℕ) (a : Fin N → Fin N → ℕ) : List (Vec (2^b) N) :=
  List.ofFn fun i : Fin N => fun j => (a j i : ZMod (2^b))

def generators (b : ℕ) (a : Fin N → Fin N → ℕ) : List (Vec (2^b) N) :=
  rows (b+1) ((equations b a).map row) (units (2^b) N)

def liftLabels (b : ℕ) (u : Fin N → ZMod 2) : Vec (2^b) N :=
  fun j => ((u j).val : ZMod (2^b))

def run (b : ℕ) (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod 2) : Bool :=
  (generators b a).all fun x => decide ((row (liftLabels b u) x).val % 2 = 0)

theorem modulus_lt (b : ℕ) : 2^b < (2:ℕ)^(b+1) :=
  Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

@[simp] theorem length_equations (b : ℕ) (a : Fin N → Fin N → ℕ) :
    (equations b a).length = N := by simp [equations]

@[simp] theorem length_generators (b : ℕ) (a : Fin N → Fin N → ℕ) :
    (generators b a).length = 2*N := by
  simp [generators, length_units, two_mul]

theorem generators_spec (b : ℕ) (a : Fin N → Fin N → ℕ) (x : Vec (2^b) N) :
    x ∈ lattice (generators b a) ↔ ∀ i, ∑ j, x j * (a j i : ZMod (2^b)) = 0 := by
  rw [generators, rows_spec (modulus_lt b), and_iff_right (mem_units _)]
  constructor
  · intro h i
    exact h _ (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i,rfl⟩, rfl⟩)
  · intro h f hf
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact h i

theorem run_spec (hb : 1 ≤ b) (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod 2) :
    run b a u = true ↔
      ∀ x : Fin N → ZMod (2^b), (∀ i, ∑ j, x j * (a j i : ZMod (2^b)) = 0) →
        (∑ j, ((x j).val : ZMod 2) * u j) = 0 := by
  let π := ZMod.castHom (dvd_pow_self 2 (show b ≠ 0 by omega)) (ZMod 2)
  let φ := π.toAddMonoidHom.comp (row (liftLabels b u))
  have test (x : Vec (2^b) N) :
      (row (liftLabels b u) x).val % 2 = 0 ↔ x ∈ φ.ker := by
    change _ ↔ π (row (liftLabels b u) x) = 0
    rw [← ZMod.val_eq_zero, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have eval (x : Vec (2^b) N) : φ x = ∑ j, ((x j).val : ZMod 2) * u j := by
    change π (∑ j, x j * ((u j).val : ZMod (2^b))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, map_natCast, ZMod.natCast_zmod_val, ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [run, List.all_eq_true]
  simp only [decide_eq_true_eq, test]
  rw [← lattice_le]
  change (∀ ⦃x⦄, x ∈ lattice (generators b a) → x ∈ φ.ker) ↔ _
  simp only [generators_spec, AddMonoidHom.mem_ker, eval]

#print axioms run_spec
end Bits.Kernel
