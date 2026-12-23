import AugFil

/-!
Le sous-quotient `Slice A B` signifie A/(A ∩ B).
Les projections, le passage au quotient et les flèches induites
sont donnés sur représentants.
-/

namespace XG.Aug
noncomputable section

variable {M N D : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup D]

abbrev Slice (A B : Submodule ℤ M) := A ⧸ B.comap A.subtype

def proj (A B : Submodule ℤ M) : A →ₗ[ℤ] Slice A B :=
  (B.comap A.subtype).mkQ

theorem proj_surj (A B : Submodule ℤ M) : Function.Surjective (proj A B) :=
  Submodule.mkQ_surjective _

theorem proj_zero {A B : Submodule ℤ M} (x : A) :
    proj A B x = 0 ↔ (x : M) ∈ B := Submodule.Quotient.mk_eq_zero _

theorem proj_eq {A B : Submodule ℤ M} (x y : A) :
    proj A B x = proj A B y ↔ (x : M) - y ∈ B := Submodule.Quotient.eq _

def onSlice {A B : Submodule ℤ M} (f : M →ₗ[ℤ] D)
    (hf : ∀ x ∈ B, f x = 0) : Slice A B →ₗ[ℤ] D :=
  (B.comap A.subtype).liftQ (f.comp A.subtype) (fun x hx => hf x hx)

@[simp] theorem onSlice_proj {A B : Submodule ℤ M} (f : M →ₗ[ℤ] D)
    (hf : ∀ x ∈ B, f x = 0) (x : A) :
    onSlice f hf (proj A B x) = f x := rfl

def sliceMap {A B : Submodule ℤ M} {C E : Submodule ℤ N} (f : M →ₗ[ℤ] N)
    (ha : ∀ x ∈ A, f x ∈ C) (hb : ∀ x ∈ B, f x ∈ E) :
    Slice A B →ₗ[ℤ] Slice C E :=
  (B.comap A.subtype).mapQ (E.comap C.subtype)
    ((f.comp A.subtype).codRestrict C (fun x => ha x x.property))
    (fun x hx => hb x hx)

@[simp] theorem sliceMap_proj {A B : Submodule ℤ M} {C E : Submodule ℤ N}
    (f : M →ₗ[ℤ] N) (ha : ∀ x ∈ A, f x ∈ C) (hb : ∀ x ∈ B, f x ∈ E) (x : A) :
    sliceMap f ha hb (proj A B x) = proj C E ⟨f x, ha x x.property⟩ := rfl

theorem sliceMap_injective {A B : Submodule ℤ M} {C E : Submodule ℤ N}
    (f : M →ₗ[ℤ] N) (ha : ∀ x ∈ A, f x ∈ C) (hb : ∀ x ∈ B, f x ∈ E)
    (hi : ∀ x ∈ A, f x ∈ E → x ∈ B) :
    Function.Injective (sliceMap f ha hb) := by
  intro x y he
  obtain ⟨x, rfl⟩ := proj_surj _ _ x
  obtain ⟨y, rfl⟩ := proj_surj _ _ y
  rw [sliceMap_proj, sliceMap_proj, proj_eq] at he
  rw [proj_eq]
  exact hi _ (Submodule.sub_mem _ x.property y.property) (by rwa [map_sub])

abbrev T (L : Type) [Group L] (a : ℕ) := Slice (fil L a) (fil L (a+1))
abbrev Tr (P : Type) [Group P] (r : ℕ) := (ZR P) ⧸ fil P r

variable {G H : Type} [Group G] [Group H]

def tMap (f : G →* H) (a : ℕ) : T G a →ₗ[ℤ] T H a :=
  sliceMap (rmap f).toLinearMap (fun _ hx => fil_map f hx) (fun _ hx => fil_map f hx)

def trMap (f : G →* H) (r : ℕ) : Tr G r →ₗ[ℤ] Tr H r :=
  (fil G r).mapQ (fil H r) (rmap f).toLinearMap (fun _ hx => fil_map f hx)

@[simp] theorem tMap_proj (f : G →* H) (a : ℕ) (x : fil G a) :
    tMap f a (proj _ _ x) = proj _ _ ⟨rmap f x, fil_map f x.property⟩ := rfl

@[simp] theorem trMap_proj (f : G →* H) (r : ℕ) (x : ZR G) :
    trMap f r ((fil G r).mkQ x) = (fil H r).mkQ (rmap f x) := rfl

end
end XG.Aug
