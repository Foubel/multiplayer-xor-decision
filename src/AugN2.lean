import AugN1
import AugShort

/-!
Le noyau du passage au tronqué donne (N2). La projection et l'inclusion
sont compatibles avec le produit sur chaque tenseur de représentants.
-/

namespace XG.Aug
noncomputable section
open scoped TensorProduct

variable {L Q P : Type} [CommGroup L] [Group Q] [Group P]

def inside (j : L →* Q) (a m : ℕ) := Kpow j a ⊓ fil Q m
abbrev Second (j : L →* Q) (a m : ℕ) := Slice (inside j a m) (inside j (a+1) m)

def linFil (π : Q →* P) (r : ℕ) : fil Q r →ₗ[ℤ] fil P r :=
  ((rmap π).toLinearMap.comp (fil Q r).subtype).codRestrict _ (fun x => fil_map π x.property)

theorem linFil_coe (π : Q →* P) (r : ℕ) (x : fil Q r) :
    (linFil π r x : ZR P) = rmap π x := rfl

theorem linFil_surj (π : Q →* P) (hπ : Function.Surjective π) (r : ℕ) :
    Function.Surjective (linFil π r) := by
  intro x
  obtain ⟨y, hy, he⟩ := fil_map_surjective π hπ x.property
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

def narrow (j : L →* Q) (a m : ℕ) : Second j a m →ₗ[ℤ] First j a :=
  sliceMap LinearMap.id (fun _ hx => hx.1) (fun _ hx => hx.1)

theorem narrow_inj (j : L →* Q) (a m : ℕ) : Function.Injective (narrow j a m) :=
  sliceMap_injective _ _ _ (fun _ hx he => ⟨he, hx.2⟩)

def reduce (j : L →* Q) (a m : ℕ) : First j a →ₗ[ℤ] FirstTr j a m :=
  sliceMap LinearMap.id (fun _ hx => Submodule.mem_sup_left hx)
    (fun _ hx => Submodule.mem_sup_left hx)

theorem reduce_narrow (j : L →* Q) (a m : ℕ) (w : Second j a m) :
    reduce j a m (narrow j a m w) = 0 := by
  obtain ⟨x, rfl⟩ := proj_surj _ _ w
  rw [reduce, narrow, sliceMap_proj, sliceMap_proj, proj_zero]
  exact Submodule.mem_sup_right x.property.2

variable {j : L →* Q} {π : Q →* P} {c : ℕ}

theorem inside_product (h : Depth j c) {a r : ℕ} {x : ZR L} (hx : x ∈ fil L a)
    (z : fil Q r) : (z : ZR Q) * rmap j x ∈ inside j a (c*a+r) :=
  ⟨kprod j _ hx, by rw [Nat.add_comm]; exact fil_mul z.property (fil_map_weight j h.weight hx)⟩

theorem Exact.second (e : Exact j π) (h : Depth j c) (a r : ℕ) :
    Pairing j a (inside j a (c*a+r)) (inside j (a+1) (c*a+r))
      (linFil π r) (fil Q r).subtype where
  surj := linFil_surj π e.surj r
  mem _ hx z := inside_product h hx z
  left _ hx z := ⟨kprod j _ hx, (inside_product h (fil_anti (Nat.le_succ _) hx) z).2⟩
  right _ hx z hz :=
    ⟨e.ker_prod (congrArg Subtype.val hz) hx, (inside_product h hx z).2⟩

attribute [local instance] freeT free_submodule

variable [Module.Free ℤ (Additive L)] {r : ℕ}

theorem narrow_mult (e : Exact j π) (h : Depth j c) (a : ℕ)
    (w : T L a ⊗[ℤ] fil P r) :
    narrow j a (c*a+r) ((e.second h a r).mult w) =
      n1 e h a ((fil P r).subtype.lTensor (T L a) w) := by
  refine (e.second h a r).induction (C := fun w =>
    narrow j a (c*a+r) ((e.second h a r).mult w) =
      n1 e h a ((fil P r).subtype.lTensor (T L a) w)) w ?_ ?_
  · intro x z
    rw [Pairing.mult_tmul, LinearMap.lTensor_tmul]
    change _ = n1 e h a (proj _ _ x ⊗ₜ[ℤ] rmap π z)
    rw [n1_tmul]
    rfl
  · intro s t hs ht; rw [map_add, map_add, map_add, map_add, hs, ht]

variable [Module.Free ℤ (Tr P r)]

theorem reduce_n1 (e : Exact j π) (h : Depth j c) (a : ℕ) (hr : 0 < r)
    (w : T L a ⊗[ℤ] ZR P) :
    reduce j a (c*a+r) (n1 e h a w) =
      n1tr e h a hr ((fil P r).mkQ.lTensor (T L a) w) := by
  refine (e.line a).induction (C := fun w =>
    reduce j a (c*a+r) (n1 e h a w) =
      n1tr e h a hr ((fil P r).mkQ.lTensor (T L a) w)) w ?_ ?_
  · intro x z
    change reduce _ _ _ (n1 e h a (proj _ _ x ⊗ₜ[ℤ] rmap π z)) =
      n1tr e h a hr ((fil P r).mkQ.lTensor (T L a) (proj _ _ x ⊗ₜ[ℤ] rmap π z))
    rw [n1_tmul, LinearMap.lTensor_tmul, n1tr_tmul]
    rfl
  · intro s t hs ht; rw [map_add, map_add, map_add, map_add, hs, ht]

theorem n2_bijective (e : Exact j π) (h : Depth j c) (a : ℕ) (hr : 0 < r) :
    Function.Bijective (e.second h a r).mult := by
  constructor
  · intro w z he
    apply tensor_sub_injective (T L a) (fil P r)
    apply (n1 e h a).injective
    rw [← narrow_mult e h, ← narrow_mult e h, he]
  · intro x
    obtain ⟨w, hw⟩ := (n1 e h a).surjective (narrow j a (c*a+r) x)
    have hz : (fil P r).mkQ.lTensor (T L a) w = 0 := by
      apply (n1tr e h a hr).injective
      rw [← reduce_n1, hw, reduce_narrow, map_zero]
    obtain ⟨z, rfl⟩ := tensor_sub_exact _ _ hz
    refine ⟨z, narrow_inj _ _ _ ?_⟩
    rw [narrow_mult e h, hw]

/-- (N2), sous la forme où le sous-quotient de l'intersection est la cible. -/
def n2 (e : Exact j π) (h : Depth j c) (a : ℕ) (hr : 0 < r) :
    T L a ⊗[ℤ] fil P r ≃ₗ[ℤ] Second j a (c*a+r) :=
  LinearEquiv.ofBijective _ (n2_bijective e h a hr)

theorem n2_tmul (e : Exact j π) (h : Depth j c) (hr : 0 < r) {a : ℕ}
    (x : fil L a) (z : fil Q r) :
    n2 e h a hr (proj _ _ x ⊗ₜ[ℤ] linFil π r z) =
      proj _ _ ⟨(z : ZR Q) * rmap j x, inside_product h x.property z⟩ :=
  (e.second h a r).mult_tmul x z

end
end XG.Aug
