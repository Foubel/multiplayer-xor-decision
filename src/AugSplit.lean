import AugGenerators

/-!
Une section équivariante de l'augmentation ℤ[G] ⊗ M → M, pour l'action
diagonale, réalise une section additive des coinvariants. La construction
est stable par tensorisation et donne l'injectivité après coinvariants
pour les inclusions compatibles.
-/

namespace XG.Aug.Rep
noncomputable section
open scoped TensorProduct

variable {G M N P : Type} [Group G] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

structure Splitting (ρ : Rep G M) where
  pack : M →ₗ[ℤ] ZR G ⊗[ℤ] M
  sum : ∀ x, sumAtoms G M (pack x) = x
  equiv : ∀ g x, pack (ρ.act g x) = ((regular G).tensor ρ).act g (pack x)

namespace Splitting

variable {ρ : Rep G M} (s : Splitting ρ)

def sectionCoin (s : Splitting ρ) : ρ.Coin →ₗ[ℤ] M :=
  ρ.desc (ρ.move.comp s.pack) (fun g x => by
    rw [LinearMap.comp_apply, s.equiv, move_act, LinearMap.comp_apply])

@[simp] theorem sectionCoin_apply (x : M) :
    s.sectionCoin (ρ.toCoin x) = ρ.move (s.pack x) := rfl

@[simp] theorem toCoin_sectionCoin (x : ρ.Coin) :
    ρ.toCoin (s.sectionCoin x) = x := by
  obtain ⟨y, rfl⟩ := ρ.toCoin_surj x
  rw [sectionCoin_apply, move_coin, s.sum]

theorem cmap_injective {σ : Rep G N} (t : Splitting σ) (u : M →ₗ[ℤ] N)
    (hu : ρ.Respects σ (MonoidHom.id G) u) (hi : Function.Injective u)
    (hc : ∀ x, t.pack (u x) = tmap LinearMap.id u (s.pack x)) :
    Function.Injective (ρ.cmap σ _ u hu) := by
  have move_id (z : ZR G ⊗[ℤ] M) : σ.move (tmap LinearMap.id u z) = u (ρ.move z) := by
    induction z using atom_tensor_induction with
    | base k x => rw [tmap_tmul, LinearMap.id_apply, move_tmul, move_tmul, hu _ _]; rfl
    | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]
  intro y z he
  obtain ⟨x, rfl⟩ := ρ.toCoin_surj y
  obtain ⟨w, rfl⟩ := ρ.toCoin_surj z
  have ht := congrArg t.sectionCoin he
  rw [cmap_toCoin, cmap_toCoin, sectionCoin_apply, sectionCoin_apply, hc, hc,
    move_id, move_id] at ht
  have hs := congrArg ρ.toCoin (hi ht)
  rwa [move_coin, move_coin, s.sum, s.sum] at hs

def assocMap (G M N : Type) [Group G] [AddCommGroup M] [AddCommGroup N] :
    (ZR G ⊗[ℤ] M) ⊗[ℤ] N →ₗ[ℤ] ZR G ⊗[ℤ] (M ⊗[ℤ] N) :=
  (TensorProduct.assoc ℤ _ _ _).toLinearMap.toAddMonoidHom.toIntLinearMap

@[simp] theorem assocMap_tmul (z : ZR G) (x : M) (y : N) :
    assocMap G M N ((z ⊗ₜ[ℤ] x) ⊗ₜ[ℤ] y) = z ⊗ₜ[ℤ] (x ⊗ₜ[ℤ] y) := rfl

theorem assoc_sum (z : ZR G ⊗[ℤ] M) (y : N) :
    sumAtoms G (M ⊗[ℤ] N) (assocMap G M N (z ⊗ₜ[ℤ] y)) =
      sumAtoms G M z ⊗ₜ[ℤ] y := by
  induction z using atom_tensor_induction with
  | base g x => rw [assocMap_tmul, sumAtoms_tmul, sumAtoms_tmul]
  | add z w hz hw =>
    rw [TensorProduct.add_tmul, map_add, map_add, map_add, TensorProduct.add_tmul, hz, hw]

theorem assoc_act (ρ : Rep G M) (σ : Rep G N) (g : G) (z : ZR G ⊗[ℤ] M) (y : N) :
    assocMap G M N ((((regular G).tensor ρ).act g z) ⊗ₜ[ℤ] (σ.act g y)) =
      ((regular G).tensor (ρ.tensor σ)).act g (assocMap G M N (z ⊗ₜ[ℤ] y)) := by
  induction z using atom_tensor_induction with
  | base k x => rw [tensor_act, assocMap_tmul, assocMap_tmul, tensor_act, tensor_act]
  | add z w hz hw =>
    rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add,
      hz, hw]

def tensor (s : Splitting ρ) (σ : Rep G N) : Splitting (ρ.tensor σ) where
  pack := (assocMap G M N).comp (tmap s.pack LinearMap.id)
  sum z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [LinearMap.comp_apply, tmap_tmul, LinearMap.id_apply, assoc_sum, s.sum]
    | add z w hz hw => rw [map_add, map_add, hz, hw]
  equiv g z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [tensor_act, LinearMap.comp_apply, LinearMap.comp_apply, tmap_tmul, tmap_tmul,
        LinearMap.id_apply, LinearMap.id_apply, s.equiv, assoc_act]
    | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]

@[simp] theorem tensor_pack (σ : Rep G N) (x : M) (y : N) :
    (s.tensor σ).pack (x ⊗ₜ[ℤ] y) = assocMap G M N (s.pack x ⊗ₜ[ℤ] y) := rfl

theorem assoc_map (u : N →ₗ[ℤ] P) (z : ZR G ⊗[ℤ] M) (y : N) :
    assocMap G M P (z ⊗ₜ[ℤ] u y) =
      tmap LinearMap.id (tmap LinearMap.id u) (assocMap G M N (z ⊗ₜ[ℤ] y)) := by
  induction z using atom_tensor_induction with
  | base g x => rfl
  | add z w hz hw =>
    rw [TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add, hz, hw]

theorem tensor_compatible (σ : Rep G N) (τ : Rep G P) (u : N →ₗ[ℤ] P) (w : M ⊗[ℤ] N) :
    (s.tensor τ).pack (tmap LinearMap.id u w) =
      tmap LinearMap.id (tmap LinearMap.id u) ((s.tensor σ).pack w) := by
  induction w using TensorProduct.inductionOn with
  | tmul x y => rw [tmap_tmul, LinearMap.id_apply, tensor_pack, tensor_pack, assoc_map]
  | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]

end Splitting
end
end XG.Aug.Rep
