import AugPairInj

/-!
Les deux isomorphismes (N1), en rang arbitraire et sur les entiers.
Le quotient T de deux puissances consécutives du noyau fournit le
modèle intrinsèque de la puissance symétrique dans ces énoncés.
-/

namespace XG.Aug
noncomputable section
open scoped TensorProduct

variable {L Q P : Type} [CommGroup L] [Group Q] [Group P]

abbrev First (j : L →* Q) (a : ℕ) := Slice (Kpow j a) (Kpow j (a+1))

abbrev FirstTr (j : L →* Q) (a m : ℕ) :=
  Slice (Kpow j a ⊔ fil Q m) (Kpow j (a+1) ⊔ fil Q m)

def toTr (π : Q →* P) (r : ℕ) : ZR Q →ₗ[ℤ] Tr P r :=
  (fil P r).mkQ.comp (rmap π).toLinearMap

theorem toTr_apply (π : Q →* P) (r : ℕ) (z : ZR Q) :
    toTr π r z = (fil P r).mkQ (rmap π z) := rfl

theorem toTr_zero (π : Q →* P) (r : ℕ) (z : ZR Q) :
    toTr π r z = 0 ↔ rmap π z ∈ fil P r :=
  Submodule.Quotient.mk_eq_zero _

theorem toTr_van {R : Type} [Ring R] (π : Q →* P) {r : ℕ}
    (ψ : Tr P r →ₗ[ℤ] R) : RightDiff.Van r (fun q => ψ (toTr π r (atom q))) := by
  refine van_from_linear (ψ.comp (toTr π r)) ?_
  intro z hz
  rw [LinearMap.comp_apply, (toTr_zero π r z).mpr (fil_map π hz), map_zero]

variable {j : L →* Q} {π : Q →* P} {c : ℕ}

namespace Exact

theorem line (e : Exact j π) (a : ℕ) :
    Pairing j a (Kpow j a) (Kpow j (a+1)) (rmap π).toLinearMap LinearMap.id where
  surj := rmap_surjective π e.surj
  mem _ hx z := kprod j z hx
  left _ hx z := kprod j z hx
  right _ hx _ hz := e.ker_prod hz hx

theorem trunc (e : Exact j π) (h : Depth j c) (a r : ℕ) :
    Pairing j a (Kpow j a ⊔ fil Q (c*a+r)) (Kpow j (a+1) ⊔ fil Q (c*a+r))
      (toTr π r) LinearMap.id where
  surj := (Submodule.mkQ_surjective _).comp (rmap_surjective π e.surj)
  mem _ hx z := Submodule.mem_sup_left (kprod j z hx)
  left _ hx z := Submodule.mem_sup_left (kprod j z hx)
  right _ hx z hz := e.trunc_prod h.weight ((toTr_zero π r z).mp hz) hx

theorem line_invariant (e : Exact j π) (q : Q) (l : L) :
    (rmap π).toLinearMap (atom (q * j l)) = (rmap π).toLinearMap (atom q) := by
  change rmap π _ = rmap π _
  rw [rmap_atom, rmap_atom, map_mul, e.kill, mul_one]

theorem trunc_invariant (e : Exact j π) (r : ℕ) (q : Q) (l : L) :
    toTr π r (atom (q * j l)) = toTr π r (atom q) :=
  congrArg (fil P r).mkQ (e.line_invariant q l)

end Exact

attribute [local instance] freeT

variable [Module.Free ℤ (Additive L)]

theorem n1_bijective (e : Exact j π) (h : Depth j c) (a : ℕ) :
    Function.Bijective (e.line a).mult := by
  let b := Module.Free.chooseBasis ℤ (Additive L)
  obtain ⟨μ, _, hμ⟩ := h.marking b
  refine ⟨(e.line a).mult_injective b hμ e.line_invariant ?_ (atomBasis P),
    (e.line a).mult_surj le_sup_left⟩
  intro ψ z hz
  exact test_k_zero hμ (fun q l => congrArg ψ (e.line_invariant q l)) (Nat.lt_succ_self _) hz

/-- Première ligne de (N1). -/
def n1 (e : Exact j π) (h : Depth j c) (a : ℕ) :
    T L a ⊗[ℤ] ZR P ≃ₗ[ℤ] First j a :=
  LinearEquiv.ofBijective _ (n1_bijective e h a)

theorem n1_tmul (e : Exact j π) (h : Depth j c) {a : ℕ}
    (x : fil L a) (z : ZR Q) :
    n1 e h a (proj _ _ x ⊗ₜ[ℤ] rmap π z) =
      proj _ _ ⟨z * rmap j x, kprod j _ x.property⟩ :=
  (e.line a).mult_tmul x z

variable {r : ℕ} [Module.Free ℤ (Tr P r)]

theorem n1tr_bijective (e : Exact j π) (h : Depth j c) (a : ℕ) (hr : 0 < r) :
    Function.Bijective (e.trunc h a r).mult := by
  let b := Module.Free.chooseBasis ℤ (Additive L)
  let d := Module.Free.chooseBasis ℤ (Tr P r)
  obtain ⟨μ, hvan, hμ⟩ := h.marking b
  refine ⟨(e.trunc h a r).mult_injective b hμ (e.trunc_invariant r) ?_ d,
    (e.trunc h a r).mult_surj (sup_le le_sup_left (le_sup_of_le_right le_sup_right))⟩
  intro ψ z hz
  obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
  have hw' : test μ (fun q => ψ (toTr π r (atom q))) a w = 0 :=
    test_k_zero hμ (fun q l => congrArg ψ (e.trunc_invariant r q l)) (Nat.lt_succ_self _) hw
  rw [map_add, hw', zero_add]
  exact test_fil_zero hvan (toTr_van π ψ) hr a hy

/-- Seconde ligne de (N1), avec m = ca + r et r ≥ 1. -/
def n1tr (e : Exact j π) (h : Depth j c) (a : ℕ) (hr : 0 < r) :
    T L a ⊗[ℤ] Tr P r ≃ₗ[ℤ] FirstTr j a (c*a+r) :=
  LinearEquiv.ofBijective _ (n1tr_bijective e h a hr)

theorem n1tr_tmul (e : Exact j π) (h : Depth j c) (hr : 0 < r) {a : ℕ}
    (x : fil L a) (z : ZR Q) :
    n1tr e h a hr (proj _ _ x ⊗ₜ[ℤ] (fil P r).mkQ (rmap π z)) =
      proj _ _ ⟨z * rmap j x, Submodule.mem_sup_left (kprod j _ x.property)⟩ :=
  (e.trunc h a r).mult_tmul x z

theorem free_firstTr (e : Exact j π) (h : Depth j c) (a : ℕ) (hr : 0 < r) :
    Module.Free ℤ (FirstTr j a (c*a+r)) := by
  let b := Module.Free.chooseBasis ℤ (T L a)
  let d := Module.Free.chooseBasis ℤ (Tr P r)
  exact Module.Free.of_basis ((b.tensorProduct d).map (n1tr e h a hr))

end
end XG.Aug
