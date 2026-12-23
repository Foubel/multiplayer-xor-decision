import AugActions

/-! Inductions linéaires sur les tenseurs et formules sur leurs générateurs. -/

namespace XG.Aug.Rep
noncomputable section
open scoped TensorProduct

variable {G H M N : Type} [Group G] [Group H] [AddCommGroup M] [AddCommGroup N]

def step (g : G) : fil G 1 := ⟨diff g, diff_mem_fil g⟩

@[simp] theorem step_val (g : G) : (step g : ZR G) = diff g := rfl
@[simp] theorem step_one : step (1 : G) = 0 := Subtype.ext diff_one

@[simp] theorem linFil_step (f : G →* H) (g : G) : linFil f 1 (step g) = step (f g) :=
  Subtype.ext (rmap_diff f g)

theorem step_mul (g h : G) : step (g*h) = (ideal G).act g (step h) + step g :=
  Subtype.ext (XG.mul_diff g h)

theorem step_induction {C : fil G 1 → Prop} (x : fil G 1)
    (base : ∀ g, C (step g)) (add : ∀ x y, C x → C y → C (x + y))
    (smul : ∀ (c : ℤ) x, C x → C (c • x)) : C x := by
  obtain ⟨z, hz⟩ := x
  have ha : z ∈ aug G := by rwa [fil_one] at hz
  let lift (z : ZR G) (hz : z ∈ aug G) : fil G 1 := ⟨z, by rwa [fil_one]⟩
  refine Submodule.span_induction (p := fun z hz => C (lift z hz)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨g, rfl⟩
    exact base g
  · exact show C 0 by rw [← step_one]; exact base 1
  · intro x y hx hy cx cy
    exact add (lift x hx) (lift y hy) cx cy
  · intro c x hx cx
    exact smul c (lift x hx) cx

theorem atom_tensor_induction {C : ZR G ⊗[ℤ] M → Prop} (z : ZR G ⊗[ℤ] M)
    (base : ∀ g y, C (atom g ⊗ₜ[ℤ] y))
    (add : ∀ s t, C s → C t → C (s + t)) : C z := by
  refine TensorProduct.inductionOn z ?_ add
  intro x y
  suffices ∀ y, C (x ⊗ₜ[ℤ] y) from this y
  induction x using atom_induction with
  | zero =>
    intro y
    have hz := base 1 0
    rw [TensorProduct.zero_tmul]
    rwa [TensorProduct.tmul_zero] at hz
  | add s t hs ht =>
    intro y
    rw [TensorProduct.add_tmul]
    exact add _ _ (hs y) (ht y)
  | smul a s hs =>
    intro y
    rw [TensorProduct.smul_tmul]
    exact hs _
  | basis g => exact base g

theorem step_tensor_induction {C : fil G 1 ⊗[ℤ] M → Prop} (z : fil G 1 ⊗[ℤ] M)
    (base : ∀ g y, C (step g ⊗ₜ[ℤ] y))
    (add : ∀ s t, C s → C t → C (s + t)) : C z := by
  refine TensorProduct.inductionOn z ?_ add
  intro x y
  suffices ∀ y, C (x ⊗ₜ[ℤ] y) from this y
  induction x using step_induction with
  | base g => exact base g
  | add s t hs ht =>
    intro y
    rw [TensorProduct.add_tmul]
    exact add _ _ (hs y) (ht y)
  | smul a s hs =>
    intro y
    rw [TensorProduct.smul_tmul]
    exact hs _

def onAtoms (f : G → M →ₗ[ℤ] N) : ZR G ⊗[ℤ] M →ₗ[ℤ] N :=
  TensorProduct.lift (extend f)

@[simp] theorem onAtoms_tmul (f : G → M →ₗ[ℤ] N) (g : G) (x : M) :
    onAtoms f (atom g ⊗ₜ[ℤ] x) = f g x := by
  change extend f (atom g) x = f g x
  rw [extend_atom]

def sumAtoms (G M : Type) [Group G] [AddCommGroup M] : ZR G ⊗[ℤ] M →ₗ[ℤ] M :=
  onAtoms (fun _ => LinearMap.id)

@[simp] theorem sumAtoms_tmul (g : G) (x : M) :
    sumAtoms G M (atom g ⊗ₜ[ℤ] x) = x := onAtoms_tmul _ _ _

def move (ρ : Rep G M) : ZR G ⊗[ℤ] M →ₗ[ℤ] M :=
  onAtoms (fun g => ρ.act g⁻¹)

@[simp] theorem move_tmul (ρ : Rep G M) (g : G) (x : M) :
    ρ.move (atom g ⊗ₜ[ℤ] x) = ρ.act g⁻¹ x := onAtoms_tmul _ _ _

theorem move_act (ρ : Rep G M) (g : G) (z : ZR G ⊗[ℤ] M) :
    ρ.move (((regular G).tensor ρ).act g z) = ρ.move z := by
  induction z using atom_tensor_induction with
  | base k x =>
    rw [tensor_act, regular_act, ← atom_mul, move_tmul, mul_inv_rev, ρ.mul, ρ.cancel',
      move_tmul]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

theorem move_coin (ρ : Rep G M) (z : ZR G ⊗[ℤ] M) :
    ρ.toCoin (ρ.move z) = ρ.toCoin (sumAtoms G M z) := by
  induction z using atom_tensor_induction with
  | base k x => rw [move_tmul, toCoin_act, sumAtoms_tmul]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

theorem move_natural (ρ : Rep G M) (σ : Rep H N) (f : G →* H) (u : M →ₗ[ℤ] N)
    (hu : ρ.Respects σ f u) (z : ZR G ⊗[ℤ] M) :
    σ.move (tmap (rmap f).toLinearMap u z) = u (ρ.move z) := by
  induction z using atom_tensor_induction with
  | base k x =>
    rw [tmap_tmul, move_tmul, hu _ _]
    change σ.move (rmap f (atom k) ⊗ₜ[ℤ] u x) = _
    rw [rmap_atom, move_tmul, map_inv]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

end
end XG.Aug.Rep
