import CycKernelTest
import CycKernelPow
import CostKernelFinish

/-!
The variable-modulus kernel test is built entirely in the existing
bounded-word program language. The machine is allowed any bit bound
d with r < 2^d, including nonminimal encodings of the modulus.
-/

namespace Bits
namespace CycKernel

variable {N r b : ℕ}

theorem enc_equations (a : Fin N → Fin N → ℕ) (ha : ∀ j i, a j i < r ^ b) :
    encL encV (equations r b a) = D.a (List.ofFn fun i : Fin N =>
      D.a (List.ofFn fun j : Fin N => D.n (a j i))) := by
  simp only [encL,equations,List.map_ofFn,Function.comp_def,encV,ZMod.val_natCast,
    Nat.mod_eq_of_lt (ha _ _)]

theorem enc_labels [NeZero r] (hb : 1 ≤ b) (u : Fin N → ZMod r) :
    encV (liftLabels b u) = D.a (List.ofFn fun j : Fin N => D.n (u j).val) := by
  have hu (j : Fin N) : (u j).val < r^b :=
    lt_of_lt_of_le (ZMod.val_lt _) (Nat.le_self_pow (by omega) _)
  simp only [encV,liftLabels,ZMod.val_natCast,Nat.mod_eq_of_lt (hu _)]

end CycKernel

def C.cycKernel {ι : Type} {g : Env ι} (N r b d : ι → ℕ) [∀ t, NeZero (r t)]
    (a : ∀ t, Fin (N t) → Fin (N t) → ℕ) (u : ∀ t, Fin (N t) → ZMod (r t))
    (hr : ∀ t, 1 < r t) (hb : ∀ t, 1 ≤ b t) (hd : ∀ t, r t < 2 ^ d t)
    (ha : ∀ t j i, a t j i < r t ^ b t)
    (hN : ∀ t, 2 * N t ≤ g.w t) (hW : ∀ t, 2 * (d t * b t) + 4 ≤ g.w t)
    (cN : C g (fun t => D.n (N t))) (cr : C g (fun t => D.n (r t)))
    (cb : C g (fun t => D.n (b t))) (cd : C g (fun t => D.n (d t)))
    (ca : C g (fun t => D.a (List.ofFn fun i : Fin (N t) =>
      D.a (List.ofFn fun j : Fin (N t) => D.n (a t j i)))))
    (cu : C g (fun t => D.a (List.ofFn fun j : Fin (N t) => D.n (u t j).val))) :
    C g (fun t => D.n (CycKernel.run (r t) (b t) (a t) (u t)).toNat) := by
  let m t := r t ^ b t
  let B t := d t * b t + 1
  let R t := CycKernel.equations (r t) (b t) (a t)
  let L t := CycKernel.generators (r t) (b t) (B t) (a t)
  let v t := CycKernel.liftLabels (b t) (u t)
  have hm (t : ι) : 1 < m t := Nat.one_lt_pow (by have := hb t; omega) (hr t)
  have hmB (t : ι) : m t < 2 ^ B t := CycKernel.modulus_lt (hd t) _
  have hB (t : ι) : 2 * B t + 2 ≤ g.w t := by unfold B; have := hW t; omega
  have hn (t : ι) : N t ≤ g.w t := by have := hN t; omega
  have hR (t : ι) : (R t).length + N t ≤ g.w t := by
    rw [CycKernel.length_equations,← two_mul]
    exact hN t
  have hL (t : ι) : (L t).length ≤ g.w t := by
    rw [CycKernel.length_generators]
    exact hN t
  have hdb (t : ι) : d t * b t ≤ g.w t := by have := hW t; omega
  have hdpos (t : ι) : 0 < d t := by
    have := hd t
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at this
    have := hr t
    omega
  have hdw (t : ι) : d t ≤ g.w t :=
    (Nat.le_mul_of_pos_right _ (hb t)).trans (hdb t)
  have hbw (t : ι) : b t ≤ g.w t :=
    (Nat.le_mul_of_pos_left _ (hdpos t)).trans (hdb t)
  have hrw (t : ι) : r t < 2 ^ g.w t :=
    (hd t).trans_le (Nat.pow_le_pow_right (by decide) (hdw t))
  let cm := C.cycPow r b (fun t => Nat.zero_lt_of_lt (hr t)) hbw
    (fun t => powBound (hmB t) (hB t) le_rfl) cr cb
  let cdb : C g (fun t => D.n (d t * b t)) :=
    C.bin .mul cd cb (fun t => small (hdw t)) (fun t => small (hbw t))
      (fun t => small (hdb t))
  let cB := cdb.nadd (C.one g) (fun t => by have := hW t; omega)
  let cR : C g (fun t => encL encV (R t)) :=
    ca.congr fun t => (CycKernel.enc_equations _ (ha t)).symm
  let cv : C g (fun t => encV (v t)) :=
    cu.congr fun t => (CycKernel.enc_labels (hb t) (u t)).symm
  let cL := Wire.solveDense m N B hm hmB hB cm cN cB R hR cR
  let ans := Wire.test m N B r hmB hB hn hrw cm cN cr L hL v cL cv
  exact ans.congr fun t =>
    congrArg (fun z : Bool => D.n z.toNat) (CycKernel.runAt_eq (hb t) (hmB t) (a t) (u t))

#print axioms C.cycKernel
end Bits

