import CostRAMResidue

/- Construct the modulus by b exact doublings in word size w > b. -/
namespace Bits.C

private theorem double_iter (d : ℕ) :
    (fun z : ℕ => z + z)^[d] 1 = 2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_two]

def powTwo {ι : Type} {g : Env ι} (b : ι → ℕ) (hw : ∀ t, b t < g.w t)
    (cb : C g (fun t => D.n (b t))) : C g (fun t => D.n (2^b t)) := by
  let c := C.iter (A := fun _ => ℕ) (fun _ => D.n) (fun _ => 1)
    (fun _ z => z + z) (fun t => (hw t).le) cb (C.one g) (by
      intro κ h e sh u hu cu
      have bound (j : κ) : (fun z : ℕ => z + z)^[u j] 1 < 2 ^ h.w j := by
        rw [double_iter, ← sh.eq]
        exact Nat.pow_lt_pow_right (by decide) ((hu j).trans (hw _))
      exact C.bin .add cu cu bound bound (by
        intro j
        change (fun z : ℕ => z + z)^[u j] 1 + (fun z : ℕ => z + z)^[u j] 1 < 2 ^ h.w j
        rw [double_iter, ← Nat.mul_two, ← Nat.pow_succ, ← sh.eq]
        exact Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt (Nat.succ_le_of_lt (hu j)) (hw _))))
  exact c.congr fun t => by rw [double_iter]

end Bits.C
