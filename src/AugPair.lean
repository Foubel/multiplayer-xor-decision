import AugLayer
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
Les formules de multiplication sur les trois sous-quotients de (N1), (N2)
sont produites par une seule construction. Deux sections additives locales
servent à définir la flèche. La formule sur représentants en garantit la
canonicité et la naturalité.
-/

namespace XG.Aug
noncomputable section
open scoped TensorProduct

variable {X Y V W L Q : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup V]
  [AddCommGroup W] [Group L] [Group Q]

def sec [Module.Free ℤ V] (f : X →ₗ[ℤ] V) (hf : Function.Surjective f) : V →ₗ[ℤ] X :=
  Classical.choose (LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf))

@[simp] theorem sec_spec [Module.Free ℤ V] (f : X →ₗ[ℤ] V) (hf : Function.Surjective f)
    (v : V) : f (sec f hf v) = v :=
  DFunLike.congr_fun (Classical.choose_spec
    (LinearMap.exists_rightInverse_of_surjective f (LinearMap.range_eq_top.mpr hf))) v

def prodLift (j : L →* Q) (x : X →ₗ[ℤ] ZR L) (y : Y →ₗ[ℤ] ZR Q) :
    X ⊗[ℤ] Y →ₗ[ℤ] ZR Q :=
  (TensorProduct.lift (LinearMap.mul ℤ (ZR Q)).flip).comp
    (TensorProduct.map ((rmap j).toLinearMap.comp x) y)

@[simp] theorem prodLift_tmul (j : L →* Q) (x : X →ₗ[ℤ] ZR L) (y : Y →ₗ[ℤ] ZR Q)
    (s : X) (t : Y) : prodLift j x y (s ⊗ₜ[ℤ] t) = y t * rmap j (x s) := by
  rfl

structure Pairing (j : L →* Q) (a : ℕ) (A B : Submodule ℤ (ZR Q))
    (p : Y →ₗ[ℤ] V) (u : Y →ₗ[ℤ] ZR Q) : Prop where
  surj : Function.Surjective p
  mem : ∀ x ∈ fil L a, ∀ y, u y * rmap j x ∈ A
  left : ∀ x ∈ fil L (a+1), ∀ y, u y * rmap j x ∈ B
  right : ∀ x ∈ fil L a, ∀ y, p y = 0 → u y * rmap j x ∈ B

namespace Pairing

variable {j : L →* Q} {a : ℕ} {A B : Submodule ℤ (ZR Q)}
    {p : Y →ₗ[ℤ] V} {u : Y →ₗ[ℤ] ZR Q} (h : Pairing j a A B p u)
    [Module.Free ℤ (T L a)] [Module.Free ℤ V]

def raw (h : Pairing j a A B p u) : T L a ⊗[ℤ] V →ₗ[ℤ] ZR Q :=
  prodLift j ((fil L a).subtype.comp (sec _ (proj_surj _ _))) (u.comp (sec p h.surj))

theorem raw_mem (w : T L a ⊗[ℤ] V) : h.raw w ∈ A := by
  induction w using TensorProduct.inductionOn with
  | tmul t v =>
    rw [raw, prodLift_tmul]
    exact h.mem _ (sec _ (proj_surj _ _) t).property _
  | add z w hz hw => rw [map_add]; exact A.add_mem hz hw

def mult (h : Pairing j a A B p u) : T L a ⊗[ℤ] V →ₗ[ℤ] Slice A B :=
  (proj A B).comp (h.raw.codRestrict A h.raw_mem)

theorem mult_tmul (x : fil L a) (y : Y) :
    h.mult (proj _ _ x ⊗ₜ[ℤ] p y) =
      proj A B ⟨u y * rmap j x, h.mem x x.property y⟩ := by
  let x' := sec _ (proj_surj (fil L a) (fil L (a+1))) (proj _ _ x)
  let y' := sec p h.surj (p y)
  have he : (x' : ZR L) - x ∈ fil L (a+1) :=
    (proj_eq x' x).mp (sec_spec _ _ _)
  have hf : p (y' - y) = 0 := by rw [map_sub, show p y' = p y from sec_spec _ _ _, sub_self]
  rw [mult, LinearMap.comp_apply, proj_eq]
  change h.raw _ - u y * rmap j x ∈ B
  rw [raw, prodLift_tmul]
  change u y' * rmap j x' - u y * rmap j x ∈ B
  have hs := B.add_mem (h.left _ he y') (h.right _ x.property _ hf)
  rw [map_sub (rmap j), mul_sub, map_sub, sub_mul, sub_add_sub_cancel] at hs
  exact hs

omit [Module.Free ℤ (T L a)] [Module.Free ℤ V] in
include h in
theorem induction {C : T L a ⊗[ℤ] V → Prop} (w : T L a ⊗[ℤ] V)
    (tmul : ∀ (x : fil L a) (y : Y), C (proj _ _ x ⊗ₜ[ℤ] p y))
    (add : ∀ z w, C z → C w → C (z + w)) : C w := by
  refine TensorProduct.inductionOn w ?_ add
  intro t v
  obtain ⟨x, rfl⟩ := proj_surj _ _ t
  obtain ⟨y, rfl⟩ := h.surj v
  exact tmul x y

theorem mult_surj {p : ZR Q →ₗ[ℤ] V} (H : Pairing j a A B p LinearMap.id)
    (cover : A ≤ Kpow j a ⊔ B) : Function.Surjective H.mult := by
  have lift : ∀ z ∈ Kpow j a, ∃ (y : A) (v : T L a ⊗[ℤ] V),
      (y : ZR Q) = z ∧ H.mult v = proj A B y := by
    intro z hz
    refine k_induction (C := fun z => ∃ (y : A) (v : T L a ⊗[ℤ] V), (y : ZR Q) = z ∧ H.mult v = proj A B y) hz ?_ ?_
    · intro w x hx
      exact ⟨⟨_, H.mem x hx w⟩, _, rfl, H.mult_tmul ⟨x, hx⟩ w⟩
    · intro z w hz hw
      obtain ⟨y, v, rfl, hv⟩ := hz
      obtain ⟨x, t, rfl, ht⟩ := hw
      exact ⟨y+x, v+t, rfl, by rw [map_add, hv, ht, map_add]⟩
  intro v
  obtain ⟨y, rfl⟩ := proj_surj A B v
  obtain ⟨z, hz, w, hw, he⟩ := Submodule.mem_sup.mp (cover y.property)
  obtain ⟨x, t, rfl, ht⟩ := lift z hz
  refine ⟨t, ht.trans ?_⟩
  symm
  rw [proj_eq, ← he, add_sub_cancel_left]
  exact hw

end Pairing
end
end XG.Aug
