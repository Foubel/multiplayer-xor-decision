import AugFoxFil

/-!
Coinvariants d'une action de groupe sur un groupe abélien.
On travaille avec les représentants, pour que tous les changements de
groupe soient visibles dans les formules de naturalité.
-/

namespace XG.Aug
noncomputable section
open scoped TensorProduct

structure Rep (G M : Type) [Group G] [AddCommGroup M] where
  act : G → M →ₗ[ℤ] M
  unit : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)

namespace Rep

variable {G H M N P D : Type} [Group G] [Group H]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup D]
  (ρ : Rep G M)

@[simp] theorem cancel (g : G) (x : M) : ρ.act g (ρ.act g⁻¹ x) = x := by
  rw [← ρ.mul, mul_inv_cancel, ρ.unit]

@[simp] theorem cancel' (g : G) (x : M) : ρ.act g⁻¹ (ρ.act g x) = x := by
  rw [← ρ.mul, inv_mul_cancel, ρ.unit]

def rel : Submodule ℤ M :=
  Submodule.span ℤ {z | ∃ g x, ρ.act g x - x = z}

abbrev Coin := M ⧸ ρ.rel

def toCoin : M →ₗ[ℤ] ρ.Coin := ρ.rel.mkQ

theorem toCoin_surj : Function.Surjective ρ.toCoin := Submodule.mkQ_surjective _

theorem toCoin_zero {x : M} : ρ.toCoin x = 0 ↔ x ∈ ρ.rel :=
  Submodule.Quotient.mk_eq_zero _

@[simp] theorem toCoin_act (g : G) (x : M) :
    ρ.toCoin (ρ.act g x) = ρ.toCoin x :=
  (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨g, x, rfl⟩)

def desc (u : M →ₗ[ℤ] N) (hu : ∀ g x, u (ρ.act g x) = u x) :
    ρ.Coin →ₗ[ℤ] N :=
  ρ.rel.liftQ u (by
    apply Submodule.span_le.mpr
    rintro z ⟨g, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hu, sub_self])

@[simp] theorem desc_toCoin (u : M →ₗ[ℤ] N) (hu : ∀ g x, u (ρ.act g x) = u x) (x : M) :
    ρ.desc u hu (ρ.toCoin x) = u x := rfl

def Respects (σ : Rep H N) (f : G →* H) (u : M →ₗ[ℤ] N) : Prop :=
  ∀ g x, u (ρ.act g x) = σ.act (f g) (u x)

def cmap (σ : Rep H N) (f : G →* H) (u : M →ₗ[ℤ] N)
    (hu : ρ.Respects σ f u) : ρ.Coin →ₗ[ℤ] σ.Coin :=
  ρ.desc (σ.toCoin.comp u) (fun g x => by
    rw [LinearMap.comp_apply, hu g x, toCoin_act, LinearMap.comp_apply])

@[simp] theorem cmap_toCoin (σ : Rep H N) (f : G →* H) (u : M →ₗ[ℤ] N)
    (hu : ρ.Respects σ f u) (x : M) :
    ρ.cmap σ f u hu (ρ.toCoin x) = σ.toCoin (u x) := rfl

def tmap (u : M →ₗ[ℤ] P) (v : N →ₗ[ℤ] D) : M ⊗[ℤ] N →ₗ[ℤ] P ⊗[ℤ] D :=
  (TensorProduct.map u v).toAddMonoidHom.toIntLinearMap

@[simp] theorem tmap_tmul (u : M →ₗ[ℤ] P) (v : N →ₗ[ℤ] D) (x : M) (y : N) :
    tmap u v (x ⊗ₜ[ℤ] y) = u x ⊗ₜ[ℤ] v y := rfl

def tensor (σ : Rep G N) : Rep G (M ⊗[ℤ] N) where
  act g := tmap (ρ.act g) (σ.act g)
  unit x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y => rw [tmap_tmul, ρ.unit, σ.unit]
    | add x y hx hy => rw [map_add, hx, hy]
  mul g h x := by
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      rw [tmap_tmul, tmap_tmul, tmap_tmul,
        ρ.mul, σ.mul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

@[simp] theorem tensor_act (σ : Rep G N) (g : G) (x : M) (y : N) :
    (ρ.tensor σ).act g (x ⊗ₜ[ℤ] y) = ρ.act g x ⊗ₜ[ℤ] σ.act g y :=
  tmap_tmul _ _ _ _

theorem Respects.tensor {ρ : Rep G M} {σ : Rep G N} {τ : Rep H P} {δ : Rep H D}
    {f : G →* H} {u : M →ₗ[ℤ] P} {v : N →ₗ[ℤ] D}
    (hu : ρ.Respects τ f u) (hv : σ.Respects δ f v) :
    (ρ.tensor σ).Respects (τ.tensor δ) f (tmap u v) := by
  intro g w
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    rw [tensor_act, tmap_tmul, hu g x, hv g y, tmap_tmul, tensor_act]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

theorem respects_id : ρ.Respects ρ (MonoidHom.id G) LinearMap.id := fun _ _ => rfl

def regular (G : Type) [Group G] : Rep G (ZR G) where
  act g := LinearMap.mulLeft ℤ (atom g)
  unit z := by rw [LinearMap.mulLeft_apply, atom_one, one_mul]
  mul g h z := by simp only [LinearMap.mulLeft_apply, atom_mul, mul_assoc]

def ideal (G : Type) [Group G] : Rep G (fil G 1) where
  act g := ((LinearMap.mulLeft ℤ (atom g)).comp (fil G 1).subtype).codRestrict _
    (fun z => fil_left _ z.property)
  unit z := Subtype.ext ((regular G).unit z)
  mul g h z := Subtype.ext ((regular G).mul g h z)

@[simp] theorem regular_act (g : G) (z : ZR G) :
    (regular G).act g z = atom g * z := rfl

@[simp] theorem ideal_act (g : G) (z : fil G 1) :
    ((ideal G).act g z : ZR G) = atom g * z := rfl

theorem ideal_respects (f : G →* H) :
    (ideal G).Respects (ideal H) f (linFil f 1) := by
  intro g z
  apply Subtype.ext
  change rmap f (atom g * (z : ZR G)) = atom (f g) * rmap f z
  rw [map_mul, rmap_atom]

end Rep
end
end XG.Aug
