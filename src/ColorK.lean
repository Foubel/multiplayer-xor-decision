import ColorFox
/-! Control of each of the integral two-sided colour filtrations in a
single Fox step. The colours need not commute. -/
namespace XG.Col
noncomputable section
open XG.Aug
variable {W V : Type} [Group W] {N : Subgroup W}

theorem kstep {n : ℕ} {C : ZR W → Prop} {z : ZR W}
    (hz : z ∈ Kpow N.subtype (n+1)) (zero : C 0)
    (add : ∀ x y, C x → C y → C (x + y))
    (smul : ∀ (c : ℤ) x, C x → C (c • x))
    (step : ∀ x ∈ Kpow N.subtype n, ∀ g : N, C (x * diff (g:W))) : C z := by
  refine k_induction hz ?_ add
  intro u s hs
  refine fil_succ_induction (C := fun z => C (u * rmap N.subtype z)) hs ?_ ?_ ?_ ?_
  · rw [map_zero,mul_zero]; exact zero
  · intro x y hx hy; rw [map_add,mul_add]; exact add _ _ hx hy
  · intro c x hx; rw [map_smul,mul_smul_comm]; exact smul c _ hx
  · intro x hx g
    rw [map_mul,rmap_diff,← mul_assoc]
    exact step _ (kprod _ _ hx) g

theorem kright [hN : N.Normal] {n : ℕ} {x : ZR W} (hx : x ∈ Kpow N.subtype n)
    (y : ZR W) : x * y ∈ Kpow N.subtype n := by
  induction y using atom_induction with
  | zero => simp
  | add s t hs ht => rw [mul_add]; exact Submodule.add_mem _ hs ht
  | smul a s hs => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hs
  | basis g =>
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      refine kstep (C := fun z => z * atom g ∈ Kpow N.subtype (n+1)) hx ?_ ?_ ?_ ?_
      · simp
      · intro s t hs ht; rw [add_mul]; exact Submodule.add_mem _ hs ht
      · intro a s hs; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hs
      · intro z hz u
        let v : N := ⟨g⁻¹ * (u:W) * g,hN.conj_mem' _ u.property g⟩
        have h : diff (u:W) * atom g = atom g * diff (v:W) := by
          rw [Aug.diff_eq,sub_mul,one_mul,atom_diff,← atom_mul]
          simp [v,← mul_assoc]
        have hv := kprod_right (ih hz) (diff_mem_fil v)
        rw [rmap_diff] at hv
        rw [mul_assoc,h,← mul_assoc]
        exact hv

variable (v : V → W) [IsFreeGroup W]

theorem descend (h : N ≤ resolved v) [N.Normal]
    {p : ℕ} {z : ZR W} (hz : z ∈ Kpow N.subtype (p+1)) :
    endpoint v (peel v z) = z ∧ ∀ i, peel v z i ∈ Kpow N.subtype p := by
  refine kstep (C := fun x => endpoint v (peel v x) = x ∧
    ∀ i, peel v x i ∈ Kpow N.subtype p) hz ?_ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add,map_add,hx.1,hy.1]
    exact ⟨rfl,fun i => by rw [Finsupp.add_apply]; exact Submodule.add_mem _ (hx.2 i) (hy.2 i)⟩
  · intro a x hx
    rw [map_smul,map_smul,hx.1]
    exact ⟨rfl,fun i => by rw [Finsupp.smul_apply]; exact Submodule.smul_mem _ _ (hx.2 i)⟩
  · intro x hx u
    let r : resolved v := ⟨u,h u.property⟩
    change endpoint v (peel v (x * diff (r:W))) = _ ∧ ∀ i,
      peel v (x * diff (r:W)) i ∈ _
    rw [peel_mul,endpoint_smul,coc_resolves]
    exact ⟨rfl,fun i => by rw [Finsupp.smul_apply,smul_eq_mul]; exact kright hx _⟩

end
end XG.Col
