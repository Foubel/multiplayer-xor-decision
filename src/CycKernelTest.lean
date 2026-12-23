import CostKernelRows
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size

/-!
Square equations modulo r^b and a label modulo r. Both the size of
the square system and the modulus are data. Counting Euclidean steps
uses an upper bound B on the number of bits in r^b. All such bounds
give the same decision. No primality or coprimality is required.
-/

namespace Bits.CycKernel
open Reduction

variable {N r b B : ℕ}

def equations (r b : ℕ) (a : Fin N → Fin N → ℕ) : List (Vec (r^b) N) :=
  List.ofFn fun i : Fin N => fun j => (a j i : ZMod (r^b))

def generators (r b B : ℕ) (a : Fin N → Fin N → ℕ) : List (Vec (r^b) N) :=
  Kernel.rows B ((equations r b a).map row) (units (r^b) N)

def liftLabels (b : ℕ) (u : Fin N → ZMod r) : Vec (r^b) N :=
  fun j => ((u j).val : ZMod (r^b))

def runAt (r b B : ℕ) (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r) : Bool :=
  (generators r b B a).all fun x => decide ((row (liftLabels b u) x).val % r = 0)

def run (r b : ℕ) [NeZero r] (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r) : Bool :=
  runAt r b (r.size*b + 1) a u

theorem modulus_lt {d : ℕ} (hd : r < 2^d) (b : ℕ) :
    r^b < 2^(d*b+1) := by
  refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [Nat.pow_mul]
  exact Nat.pow_le_pow_left hd.le b

@[simp] theorem length_equations (r b : ℕ) (a : Fin N → Fin N → ℕ) :
    (equations r b a).length = N := by simp [equations]

@[simp] theorem length_generators (r b B : ℕ) (a : Fin N → Fin N → ℕ) :
    (generators r b B a).length = 2*N := by
  simp [generators,length_units,two_mul]

variable [NeZero r]

theorem generators_spec (hB : r^b < 2^B) (a : Fin N → Fin N → ℕ) (x : Vec (r^b) N) :
    x ∈ lattice (generators r b B a) ↔ ∀ i, ∑ j, x j * (a j i : ZMod (r^b)) = 0 := by
  rw [generators,Kernel.rows_spec hB,and_iff_right (mem_units _)]
  constructor
  · intro h i
    exact h _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
  · intro h f hf
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact h i

theorem runAt_spec (hb : 1 ≤ b) (hB : r^b < 2^B)
    (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r) :
    runAt r b B a u = true ↔
      ∀ x : Fin N → ZMod (r^b), (∀ i, ∑ j, x j * (a j i : ZMod (r^b)) = 0) →
        (∑ j, ((x j).val : ZMod r) * u j) = 0 := by
  let π := ZMod.castHom (dvd_pow_self r (show b ≠ 0 by omega)) (ZMod r)
  let φ := π.toAddMonoidHom.comp (row (liftLabels b u))
  have test (x : Vec (r^b) N) :
      (row (liftLabels b u) x).val % r = 0 ↔ x ∈ φ.ker := by
    change _ ↔ π (row (liftLabels b u) x) = 0
    rw [← ZMod.val_eq_zero,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast]
  have eval (x : Vec (r^b) N) : φ x = ∑ j, ((x j).val : ZMod r) * u j := by
    change π (∑ j, x j * ((u j).val : ZMod (r^b))) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,map_natCast,ZMod.natCast_zmod_val,ZMod.castHom_apply,ZMod.cast_eq_val]
  rw [runAt,List.all_eq_true]
  simp only [decide_eq_true_eq,test]
  rw [← lattice_le]
  change (∀ ⦃x⦄, x ∈ lattice (generators r b B a) → x ∈ φ.ker) ↔ _
  simp only [generators_spec hB,AddMonoidHom.mem_ker,eval]

theorem run_spec (hb : 1 ≤ b) (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r) :
    run r b a u = true ↔
      ∀ x : Fin N → ZMod (r^b), (∀ i, ∑ j, x j * (a j i : ZMod (r^b)) = 0) →
        (∑ j, ((x j).val : ZMod r) * u j) = 0 :=
  runAt_spec hb (modulus_lt (Nat.lt_size_self r) b) a u

theorem runAt_eq (hb : 1 ≤ b) (hB : r^b < 2^B)
    (a : Fin N → Fin N → ℕ) (u : Fin N → ZMod r) :
    runAt r b B a u = run r b a u :=
  Bool.eq_iff_iff.mpr ((runAt_spec hb hB a u).trans (run_spec hb a u).symm)

#print axioms run_spec
end Bits.CycKernel

