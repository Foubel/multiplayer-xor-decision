import AugIntegral

/-!
Identification littérale de la notation Kᵃ. Pour un noyau central
le produit à gauche et le produit à droite donnent le même idéal.
-/

namespace XG.Aug
noncomputable section
open scoped Pointwise

variable {L Q P : Type} [Group L] [Group Q] [Group P]
  {j : L →* Q} {π : Q →* P}

theorem rmap_central (hc : ∀ l q, j l * q = q * j l)
    (x : ZR L) (y : ZR Q) : rmap j x * y = y * rmap j x := by
  induction x using atom_induction with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add s t hs ht => rw [map_add, add_mul, hs, ht, mul_add]
  | smul a s hs => rw [map_smul, smul_mul_assoc, hs, mul_smul_comm]
  | basis l =>
    rw [rmap_atom]
    induction y using atom_induction with
    | zero => rw [zero_mul, mul_zero]
    | add s t hs ht => rw [mul_add, hs, ht, add_mul]
    | smul a s hs => rw [mul_smul_comm, hs, smul_mul_assoc]
    | basis q => rw [← atom_mul, hc, atom_mul]

theorem kright (hc : ∀ l q, j l * q = q * j l) {a : ℕ} {z : ZR Q}
    (hz : z ∈ Kpow j a) (w : ZR Q) : z * w ∈ Kpow j a := by
  refine k_induction (C := fun z => z * w ∈ Kpow j a) hz ?_ ?_
  · intro y x hx; rw [mul_assoc, rmap_central hc, ← mul_assoc]; exact kprod _ _ hx
  · intro x y hx hy; rw [add_mul]; exact Submodule.add_mem _ hx hy

theorem kadd (hc : ∀ l q, j l * q = q * j l) (a b : ℕ) :
    Kpow j (a+b) = Kpow j a * Kpow j b := by
  apply le_antisymm
  · intro z hz
    refine k_induction hz ?_ (fun _ _ => Submodule.add_mem _)
    intro w x hx
    rw [fil_add] at hx
    refine Submodule.mul_induction_on (C := fun x => w * rmap j x ∈ Kpow j a * Kpow j b)
      hx ?_ ?_
    · intro u hu v hv
      have hh := Submodule.mul_mem_mul (kprod j w hu) (kprod j 1 hv)
      rwa [map_mul, ← mul_assoc, ← one_mul (rmap j v)]
    · intro u v hu hv; rw [map_add, mul_add]; exact Submodule.add_mem _ hu hv
  · apply Submodule.mul_le.mpr
    intro x hx y hy
    refine k_induction (C := fun y => x * y ∈ Kpow j (a+b)) hy ?_ ?_
    · intro t w hw; rw [← mul_assoc]; exact kprod_right (kright hc hx _) hw
    · intro u v hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv

theorem kpow_succ (hc : ∀ l q, j l * q = q * j l) (a : ℕ) :
    Kpow j (a+1) = Kpow j 1 ^ (a+1) := by
  induction a with
  | zero => rw [pow_one]
  | succ a ih => rw [kadd hc (a+1) 1, ih, pow_succ _ (a+1)]

theorem kpow_kernel (e : Exact j π) (hc : ∀ l q, j l * q = q * j l) (a : ℕ) :
    Kpow j (a+1) = LinearMap.ker (rmap π).toLinearMap ^ (a+1) := by
  rw [e.ker_eq, kpow_succ hc]

theorem dimKpow (G : Type) [Group G] (c a : ℕ) :
    Kpow (inc G c) (a+1) =
      LinearMap.ker (rmap (descend G c)).toLinearMap ^ (a+1) :=
  kpow_kernel (layer_exact G c) inc_central a

end
end XG.Aug
