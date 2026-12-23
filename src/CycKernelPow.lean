import CostRAMResidue

/-!
The base and exponent are read from the environment. The accumulator
always equals the current power, and every intermediate product fits
in one word. The exponent is bounded by the loop limit.
-/

namespace Bits.C

private theorem mul_iter (r b : ℕ) :
    (fun z : ℕ => z * r)^[b] 1 = r^b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply',ih,Nat.pow_succ]

def cycPow {ι : Type} {g : Env ι} (r b : ι → ℕ)
    (hr : ∀ t, 0 < r t) (hb : ∀ t, b t ≤ g.w t)
    (hw : ∀ t, r t ^ b t < 2 ^ g.w t)
    (cr : C g (fun t => D.n (r t))) (cb : C g (fun t => D.n (b t))) :
    C g (fun t => D.n (r t ^ b t)) := by
  let c := C.iter (A := fun _ => ℕ) (fun _ => D.n) (fun _ => 1)
    (fun t z => z * r t) hb cb (C.one g) (by
      intro κ h e sh u hu cu
      have bound (j : κ) {i : ℕ} (hi : i ≤ b (e j)) : r (e j) ^ i < 2 ^ h.w j := by
        rw [← sh.eq]
        exact (Nat.pow_le_pow_right (hr _) hi).trans_lt (hw _)
      refine C.bin .mul cu (cr.wk sh) ?_ ?_ ?_
      · intro j
        rw [mul_iter]
        exact bound j (hu j).le
      · intro j
        simpa using bound j (show 1 ≤ b (e j) from Nat.zero_lt_of_lt (hu j))
      · intro j
        change (fun z : ℕ => z * r (e j))^[u j] 1 * r (e j) < 2 ^ h.w j
        rw [mul_iter,← Nat.pow_succ]
        exact bound j (hu j))
  exact c.congr fun t => by rw [mul_iter]

end Bits.C

