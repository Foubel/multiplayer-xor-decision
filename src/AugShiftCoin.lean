import AugSplitFox

/-!
Le décalage élémentaire des coinvariants. Si la représentation Y possède
une section équivariante de l'augmentation, la suite

  0 → (I(G) ⊗ Y)_G → Y → Y_G → 0

est exacte. Toutes les flèches de la suite sont naturelles. La section
auxiliaire ne sert que pour l'injectivité de la première flèche.
-/

namespace XG.Aug.Rep
noncomputable section
open scoped TensorProduct

variable {G H M N : Type} [Group G] [Group H] [AddCommGroup M] [AddCommGroup N]
  (ρ : Rep G M)

abbrev shift : Rep G (fil G 1 ⊗[ℤ] M) := (ideal G).tensor ρ

theorem shift_respects (σ : Rep H N) (f : G →* H) (u : M →ₗ[ℤ] N)
    (hu : ρ.Respects σ f u) :
    ρ.shift.Respects σ.shift f (tmap (linFil f 1) u) :=
  (ideal_respects f).tensor hu

def rawShift : fil G 1 ⊗[ℤ] M →ₗ[ℤ] M :=
  ρ.move.comp (tmap (fil G 1).subtype LinearMap.id)

theorem rawShift_act (g : G) (z : fil G 1 ⊗[ℤ] M) :
    ρ.rawShift (ρ.shift.act g z) = ρ.rawShift z := by
  have hs : (ideal G).Respects (regular G) (MonoidHom.id G) (fil G 1).subtype :=
    fun _ _ => rfl
  rw [rawShift, LinearMap.comp_apply, LinearMap.comp_apply]
  exact (congrArg ρ.move ((hs.tensor ρ.respects_id) g z)).trans (ρ.move_act _ _)

def lower : ρ.shift.Coin →ₗ[ℤ] M := ρ.shift.desc ρ.rawShift ρ.rawShift_act

def piece (g : G) : M →ₗ[ℤ] ρ.shift.Coin :=
  ρ.shift.toCoin.comp (TensorProduct.mk ℤ _ _ (step g))

theorem piece_def (g : G) (x : M) : ρ.piece g x = ρ.shift.toCoin (step g ⊗ₜ[ℤ] x) := rfl

theorem lower_piece (g : G) (x : M) : ρ.lower (ρ.piece g x) = ρ.act g⁻¹ x - x := by
  change ρ.move (diff g ⊗ₜ[ℤ] x) = _
  rw [diff_eq, ← atom_one, TensorProduct.sub_tmul, map_sub, move_tmul, move_tmul,
    inv_one, ρ.unit]

theorem piece_induction {C : ρ.shift.Coin → Prop} (x : ρ.shift.Coin)
    (base : ∀ g y, C (ρ.piece g y)) (add : ∀ x y, C x → C y → C (x + y)) : C x := by
  obtain ⟨z, rfl⟩ := ρ.shift.toCoin_surj x
  induction z using step_tensor_induction with
  | base g y => exact base g y
  | add z w hz hw => rw [map_add]; exact add _ _ hz hw

theorem lower_kernel (x : M) :
    ρ.toCoin x = 0 ↔ ∃ z, ρ.lower z = x := by
  constructor
  · intro hx
    rw [toCoin_zero, rel] at hx
    change x ∈ ρ.lower.range
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, y, rfl⟩ := hx
      exact ⟨ρ.piece g⁻¹ y, by rw [lower_piece, inv_inv]⟩
    | zero => exact Submodule.zero_mem _
    | add z w _ _ hz hw => exact Submodule.add_mem _ hz hw
    | smul a z _ hz => exact Submodule.smul_mem _ _ hz
  · rintro ⟨z, rfl⟩
    induction z using ρ.piece_induction with
    | base g y => rw [lower_piece, map_sub, toCoin_act, sub_self]
    | add z w hz hw => rw [map_add, map_add, hz, hw, zero_add]

theorem lower_natural (σ : Rep H N) (f : G →* H) (u : M →ₗ[ℤ] N)
    (hu : ρ.Respects σ f u) (z : ρ.shift.Coin) :
    σ.lower (ρ.shift.cmap σ.shift f _ (ρ.shift_respects σ f u hu) z) = u (ρ.lower z) := by
  induction z using ρ.piece_induction with
  | base g y =>
    rw [lower_piece, piece_def, cmap_toCoin, tmap_tmul, linFil_step, ← piece_def, lower_piece,
      map_sub, hu _ _, map_inv]
  | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]

theorem piece_translate (g k : G) (x : M) :
    ρ.piece (g⁻¹*k) (ρ.act g⁻¹ x) = ρ.piece k x - ρ.piece g x := by
  have he : (ideal G).act g (step (g⁻¹*k)) = step k - step g := by
    have h := step_mul g (g⁻¹*k)
    rw [mul_inv_cancel_left] at h
    exact (eq_sub_of_add_eq h.symm)
  rw [piece_def, ← toCoin_act ρ.shift g, tensor_act, he, ρ.cancel, TensorProduct.sub_tmul,
    map_sub, piece_def, piece_def]

def peel : ZR G ⊗[ℤ] M →ₗ[ℤ] ρ.shift.Coin := onAtoms ρ.piece

theorem peel_translate (g : G) (w : ZR G ⊗[ℤ] M) :
    ρ.peel (((regular G).tensor ρ).act g⁻¹ w) =
      ρ.peel w - ρ.piece g (sumAtoms G M w) := by
  induction w using atom_tensor_induction with
  | base k x =>
    rw [tensor_act, regular_act, ← atom_mul, peel, onAtoms_tmul, onAtoms_tmul,
      sumAtoms_tmul, piece_translate]
  | add s t hs ht =>
    rw [map_add, map_add, hs, ht, map_add, map_add, map_add, add_sub_add_comm]

theorem lower_inj (s : Splitting ρ) : Function.Injective ρ.lower := by
  refine Function.LeftInverse.injective (g := fun y => -(ρ.peel (s.pack y))) ?_
  intro z
  change -(ρ.peel (s.pack (ρ.lower z))) = z
  induction z using ρ.piece_induction with
  | base g x =>
    rw [lower_piece, map_sub, s.equiv, map_sub, peel_translate, s.sum]
    abel
  | add z w hz hw => rw [map_add, map_add, map_add, neg_add, hz, hw]

end
end XG.Aug.Rep
