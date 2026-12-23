import Goals

/-!
Le sous-espace fermé engendré par l'orbite d'un vecteur sous un alphabet
d'opérateurs s'injecte dans les fonctions complexes sur les mots. Lorsque
l'alphabet est de type Type, cet espace se transporte à Type sans aucune
hypothèse sur l'univers du Hilbert ambiant.
-/
namespace XG.Binary.Cyclic
noncomputable section
universe u v

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem transport {W : Type v} [CompleteSpace V] (f : W ≃ V) :
    ∃ (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (_ : CompleteSpace W),
      Nonempty (W ≃ₗᵢ[ℂ] V) := by
  let : AddCommGroup W := f.addCommGroup
  let : Module ℂ W := f.addEquiv.module ℂ
  let l : W ≃ₗ[ℂ] V := f.addEquiv.linearEquiv ℂ
  let : NormedAddCommGroup W := NormedAddCommGroup.induced _ _ l l.injective
  let : InnerProductSpace ℂ W := InnerProductSpace.induced l
  let e : W ≃ₗᵢ[ℂ] V := ⟨l,fun _ => rfl⟩
  exact ⟨inferInstance,inferInstance,e.toIsometryEquiv.completeSpace,⟨e⟩⟩

variable {ι : Type} (P : ι → V →L[ℂ] V) (ξ : V)

def orbit (l : List ι) : V := (l.map P).prod ξ

def space : Submodule ℂ V := (Submodule.span ℂ (Set.range (orbit P ξ))).topologicalClosure

theorem space_closed : IsClosed (space P ξ : Set V) := Submodule.isClosed_topologicalClosure _

theorem space_le {S : Submodule ℂ V} (hs : IsClosed (S : Set V))
    (h : ∀ l, orbit P ξ l ∈ S) : space P ξ ≤ S := by
  apply Submodule.topologicalClosure_minimal _ _ hs
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  exact h l

theorem orbit_mem (l : List ι) : orbit P ξ l ∈ space P ξ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self l))

theorem mem : ξ ∈ space P ξ := orbit_mem P ξ []

theorem stable (i : ι) {x : V} (hx : x ∈ space P ξ) : P i x ∈ space P ξ := by
  let S := (space P ξ).comap (P i).toLinearMap
  have hs : IsClosed (S : Set V) := (space_closed P ξ).preimage (P i).continuous
  exact space_le P ξ hs (fun l => orbit_mem P ξ (i::l)) hx

def coordinates (x : space P ξ) (l : List ι) : ℂ := inner ℂ x.1 (orbit P ξ l)

theorem coords_injective : Function.Injective (coordinates P ξ) := by
  intro x y he
  let φ := innerSL ℂ (x.1 - y.1)
  have h : space P ξ ≤ φ.ker := by
    apply space_le _ _ φ.isClosed_ker
    intro l
    change inner ℂ (x.1 - y.1) (orbit P ξ l) = 0
    rw [inner_sub_left,sub_eq_zero]
    exact congrFun he l
  have hz : inner ℂ (x.1 - y.1) (x.1 - y.1) = 0 := h (Submodule.sub_mem _ x.2 y.2)
  exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hz))

theorem model [CompleteSpace V] :
    ∃ (W : Type v) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (f : W →ₗᵢ[ℂ] V), ξ ∈ Set.range f ∧
        ∀ i w, P i (f w) ∈ Set.range f := by
  let : IsClosed (space P ξ : Set V) := space_closed _ _
  let : CompleteSpace (space P ξ) := IsClosed.completeSpace_coe
  let W : Type v := ULift.{v} (Set.range (coordinates P ξ))
  let e : W ≃ space P ξ := Equiv.ulift.trans (Equiv.ofInjective _ (coords_injective P ξ)).symm
  obtain ⟨g,i,c,⟨E⟩⟩ := transport e
  let f := (space P ξ).subtypeₗᵢ.comp E.toLinearIsometry
  have H (v : V) (hv : v ∈ space P ξ) : v ∈ Set.range f := by
    obtain ⟨w,hw⟩ := E.surjective ⟨v,hv⟩
    exact ⟨w,congrArg Subtype.val hw⟩
  exact ⟨W,g,i,c,f,H ξ (mem _ _),fun j w => H _ (stable _ _ j (E w).2)⟩

variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (f : W →ₗᵢ[ℂ] V) (T : V →L[ℂ] V)

/-- Restriction d'un opérateur à une copie isométrique invariante. -/
theorem restrict (h : ∀ w, T (f w) ∈ Set.range f) :
    ∃ A : W →L[ℂ] W, ∀ w, f (A w) = T (f w) := by
  let a (w : W) := (h w).choose
  have ha (w : W) : f (a w) = T (f w) := (h w).choose_spec
  let l : W →ₗ[ℂ] W := {
    toFun := a
    map_add' := by
      intro x y
      apply f.injective
      rw [ha,map_add,map_add,map_add,ha,ha]
    map_smul' := by
      intro c x
      apply f.injective
      rw [ha,map_smul,map_smul,map_smul,ha]
      rfl }
  have hc : Continuous a := by
    apply f.isEmbedding.continuous_iff.mpr
    simpa only [Function.comp_def,ha] using T.continuous.comp f.continuous
  exact ⟨⟨l,hc⟩,ha⟩

#print axioms XG.Binary.Cyclic.model
#print axioms XG.Binary.Cyclic.restrict
end
end XG.Binary.Cyclic
