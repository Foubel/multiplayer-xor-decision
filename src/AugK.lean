import AugSlice

/-!
Le sous-module Kₐ est engendré par les produits z · j(x), avec x ∈ I(L)^a.
Nous vérifions le noyau de la projection, la filtration, et la fonctorialité.
-/

namespace XG.Aug
noncomputable section
open scoped Pointwise

variable {L Q P L' Q' : Type} [Group L] [Group Q] [Group P] [Group L'] [Group Q']

def Kpow (j : L →* Q) (a : ℕ) : Submodule ℤ (ZR Q) :=
  (⊤ : Submodule ℤ (ZR Q)) * (fil L a).map (rmap j).toLinearMap

theorem kprod (j : L →* Q) {a : ℕ} (z : ZR Q) {x : ZR L} (hx : x ∈ fil L a) :
    z * rmap j x ∈ Kpow j a :=
  Submodule.mul_mem_mul Submodule.mem_top ⟨x, hx, rfl⟩

theorem k_induction {j : L →* Q} {a : ℕ} {C : ZR Q → Prop} {z : ZR Q}
    (hz : z ∈ Kpow j a) (mul : ∀ (z : ZR Q) x, x ∈ fil L a → C (z * rmap j x))
    (add : ∀ x y, C x → C y → C (x + y)) : C z := by
  refine Submodule.mul_induction_on hz ?_ add
  intro t _ y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
  exact mul _ _ hx

@[simp] theorem kzero (j : L →* Q) : Kpow j 0 = ⊤ := by
  apply top_unique
  intro z _
  simpa only [map_one, mul_one] using kprod j z (show (1 : ZR L) ∈ fil L 0 from Submodule.mem_top)

theorem kanti (j : L →* Q) {a b : ℕ} (h : a ≤ b) : Kpow j b ≤ Kpow j a := by
  intro z hz
  exact k_induction hz (fun _ _ hx => kprod j _ (fil_anti h hx))
    (fun _ _ => Submodule.add_mem _)

theorem kleft (j : L →* Q) {a : ℕ} (z : ZR Q) {w : ZR Q} (hw : w ∈ Kpow j a) :
    z * w ∈ Kpow j a := by
  refine k_induction (C := fun y => z * y ∈ Kpow j a) hw ?_ ?_
  · intro y x hx; rw [← mul_assoc]; exact kprod _ _ hx
  · intro x y hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy

theorem kfilter (j : L →* Q) {c : ℕ} (h : ∀ l, diff (j l) ∈ fil Q c) (a : ℕ) :
    Kpow j a ≤ fil Q (c*a) := by
  intro z hz
  exact k_induction hz (fun _ _ hx => fil_left _ (fil_map_weight j h hx))
    (fun _ _ => Submodule.add_mem _)

theorem kmap {j : L →* Q} {j' : L' →* Q'} (f : L →* L') (g : Q →* Q')
    (hs : g.comp j = j'.comp f) {a : ℕ} {z : ZR Q} (hz : z ∈ Kpow j a) :
    rmap g z ∈ Kpow j' a := by
  refine k_induction (C := fun z => rmap g z ∈ Kpow j' a) hz ?_ ?_
  · intro y x hx
    rw [map_mul, rmap_comp_apply, hs, ← rmap_comp_apply]
    exact kprod _ _ (fil_map f hx)
  · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy

theorem kprod_right {j : L →* Q} {a b : ℕ} {z : ZR Q} (hz : z ∈ Kpow j a)
    {x : ZR L} (hx : x ∈ fil L b) : z * rmap j x ∈ Kpow j (a+b) := by
  refine k_induction (C := fun w => w * rmap j x ∈ Kpow j (a+b)) hz ?_ ?_
  · intro w y hy
    rw [mul_assoc, ← map_mul]
    exact kprod _ _ (fil_mul hy hx)
  · intro u v hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv

/-- Seule l'exactitude au milieu et à droite intervient dans ces calculs. -/
structure Exact (j : L →* Q) (π : Q →* P) : Prop where
  surj : Function.Surjective π
  ker : ∀ q, π q = 1 ↔ ∃ l, j l = q

namespace Exact
variable {j : L →* Q} {π : Q →* P}

theorem kill (e : Exact j π) (l : L) : π (j l) = 1 :=
  (e.ker _).mpr ⟨l, rfl⟩

theorem equiv (e : Exact j π) {s t : Q} (h : π s = π t) :
    atom s - atom t ∈ Kpow j 1 := by
  obtain ⟨l, hl⟩ := (e.ker (t⁻¹ * s)).mp (by rw [map_mul, map_inv, h, inv_mul_cancel])
  have k := kprod j (atom t) (diff_mem_fil l)
  rw [rmap_diff, hl, atom_diff, mul_inv_cancel_left] at k
  exact k

theorem ker_le (e : Exact j π) {z : ZR Q} (h : rmap π z = 0) : z ∈ Kpow j 1 := by
  choose s hs using e.surj
  let f := extend (fun p => atom (s p))
  have fact : ∀ y : ZR Q, y - f (rmap π y) ∈ Kpow j 1 := by
    intro y
    induction y using atom_induction with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul a x hx =>
      rw [map_smul, map_smul, ← smul_sub]
      exact Submodule.smul_mem _ _ hx
    | basis q =>
      rw [rmap_atom, show f (atom (π q)) = atom (s (π q)) from extend_atom _ _]
      exact e.equiv (hs _).symm
  simpa only [h, map_zero, sub_zero] using fact z

theorem pow_one_le_ker (e : Exact j π) {z : ZR Q} (h : z ∈ Kpow j 1) :
    rmap π z = 0 := by
  refine k_induction (C := fun z => rmap π z = 0) h ?_ ?_
  · intro y x hx
    rw [map_mul]
    suffices h0 : rmap π (rmap j x) = 0 by rw [h0, mul_zero]
    rw [fil_one] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      rw [rmap_diff, rmap_diff, e.kill, diff_one]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, zero_add]
    | smul a x _ hx => rw [map_smul, map_smul, hx, smul_zero]
  · intro x y hx hy; rw [map_add, hx, hy, zero_add]

theorem ker_eq (e : Exact j π) : LinearMap.ker (rmap π).toLinearMap = Kpow j 1 :=
  le_antisymm (fun _ hx => e.ker_le hx) (fun _ hx => e.pow_one_le_ker hx)

theorem ker_prod (e : Exact j π) {z : ZR Q} (hz : rmap π z = 0)
    {a : ℕ} {x : ZR L} (hx : x ∈ fil L a) : z * rmap j x ∈ Kpow j (a+1) := by
  rw [Nat.add_comm a 1]
  exact kprod_right (e.ker_le hz) hx

theorem trunc_prod (e : Exact j π) {c : ℕ} (hj : ∀ l, diff (j l) ∈ fil Q c)
    {z : ZR Q} {r : ℕ} (hz : rmap π z ∈ fil P r)
    {a : ℕ} {x : ZR L} (hx : x ∈ fil L a) :
    z * rmap j x ∈ Kpow j (a+1) ⊔ fil Q (c*a+r) := by
  obtain ⟨w, hw, hwz⟩ := fil_map_surjective π e.surj hz
  have hk := e.ker_prod (show rmap π (z - w) = 0 by rw [map_sub, hwz, sub_self]) hx
  have hm := fil_mul hw (fil_map_weight j hj hx)
  rw [Nat.add_comm] at hm
  exact Submodule.mem_sup.mpr ⟨_, hk, _, hm, by rw [sub_mul, sub_add_cancel]⟩

end Exact
end
end XG.Aug
