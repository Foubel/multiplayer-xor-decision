import AugPair

/-!
Le test diagonal du produit. Une relation dans le but est testée
simultanément sur tous les monômes, puis sur chacune des coordonnées
d'une base du second facteur. La valeur diagonale est a! et les
coefficients de la relation restent entiers.
-/

namespace XG.Aug
noncomputable section
open scoped TensorProduct

variable {ι κ L Q V : Type} [CommGroup L] [Group Q] [AddCommGroup V]

private def coord (ι : Type) (d : Module.Basis κ ℤ V) (i : κ) : V →ₗ[ℤ] Poly ι :=
  (LinearMap.toSpanSingleton ℤ _ (1 : Poly ι)).comp (d.coord i)

private theorem coord_self (ι : Type) (d : Module.Basis κ ℤ V) (i : κ) :
    coord ι d i (d i) = 1 := by
  rw [coord, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul]

private theorem coord_other (ι : Type) (d : Module.Basis κ ℤ V) {i j : κ} (h : i ≠ j) :
    coord ι d i (d j) = 0 := by
  rw [coord, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne h, zero_smul]

namespace Pairing

variable {j : L →* Q} {a : ℕ} {A B : Submodule ℤ (ZR Q)}
    {p : ZR Q →ₗ[ℤ] V} (h : Pairing j a A B p LinearMap.id)
    [Module.Free ℤ (T L a)] [Module.Free ℤ V]
    (b : Module.Basis ι ℤ (Additive L)) {μ : Q → Poly ι}
    (hμ : ∀ q l, μ (q * j l) = μ q + tagLinear b (Additive.ofMul l))
    (hp : ∀ q l, p (atom (q * j l)) = p (atom q))
    (valid : ∀ (ψ : V →ₗ[ℤ] Poly ι) z, z ∈ B → test μ (fun q => ψ (p (atom q))) a z = 0)

include hμ hp in
theorem mult_test (ψ : V →ₗ[ℤ] Poly ι) (s : Tags ι a) (v : V) :
    onSlice _ (valid ψ) (h.mult (clsMono b s ⊗ₜ[ℤ] v)) =
      (a.factorial : Poly ι) * label s * ψ v := by
  obtain ⟨z, rfl⟩ := h.surj v
  rw [clsMono, h.mult_tmul, onSlice_proj]
  have he := test_mono b (ψ := fun q => ψ (p (atom q))) hμ
    (fun q l => congrArg ψ (hp q l)) s.val z
  have hext : extend (fun q => ψ (p (atom q))) = ψ.comp p := extend_linear (ψ.comp p)
  rw [s.property, hext, LinearMap.comp_apply] at he
  exact he

include hμ hp valid in
theorem mult_injective (d : Module.Basis κ ℤ V) :
    Function.Injective h.mult := by
  let c := (tBasis b a).tensorProduct d
  let F (i : Tags ι a × κ) : Slice A B →ₗ[ℤ] ℚ :=
    (pick i.1.val).comp (onSlice _ (valid (coord ι d i.2)))
  have read (s : Tags ι a) (i : κ) (t : Tags ι a) (k : κ) :
      F (s, i) ((h.mult ∘ c) (t, k)) =
        pick s.val ((a.factorial : Poly ι) * label t.val * coord ι d i (d k)) := by
    change pick s.val (onSlice _ (valid (coord ι d i))
      (h.mult (((tBasis b a).tensorProduct d) (t, k)))) = _
    rw [Module.Basis.tensorProduct_apply, tBasis_apply, h.mult_test b hμ hp valid]
  apply LinearMap.injective_of_linearIndependent c.span_eq
  refine independent_by _ F ?_ ?_
  · rintro ⟨s, i⟩
    erw [read, coord_self, mul_one]
    exact pick_factorial_ne_zero _ _
  · rintro ⟨s, i⟩ ⟨t, k⟩ hne
    erw [read]
    by_cases h : i = k
    · subst k
      have hst : s.val ≠ t.val := fun he => hne (Prod.ext (Subtype.ext he) rfl)
      rw [coord_self, mul_one, pick_factorial, pick_other hst, mul_zero]
    · rw [coord_other _ _ h, mul_zero, map_zero]

end Pairing
end
end XG.Aug
