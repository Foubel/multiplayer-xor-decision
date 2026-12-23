import ChainShift
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
The degreewise tensor product and its connectivity estimate. The
splittings used here are chosen separately in each simplicial degree.
-/

namespace XG.Chain
noncomputable section
open scoped TensorProduct

/-- A free abelian target allows a section of any surjection. -/
lemma split_surj {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] (f : M →ₗ[ℤ] N) (hf : Function.Surjective f) :
    ∃ g : N →ₗ[ℤ] M, ∀ x, f (g x) = x := by
  let b := Module.Free.chooseBasis ℤ N
  choose v hv using fun i => hf (b i)
  let g := b.constr ℤ v
  have he : f.comp g = LinearMap.id := by
    apply b.ext
    intro i
    simp [g, hv]
  exact ⟨g, fun x => DFunLike.congr_fun he x⟩

namespace Sim

open TensorProduct

lemma tensorSquare {P Q R S T U V W : Type}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]
    [AddCommGroup T] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    {f : P →ₗ[ℤ] Q} {g : Q →ₗ[ℤ] R} {h : P →ₗ[ℤ] S} {k : S →ₗ[ℤ] R}
    {a : T →ₗ[ℤ] U} {b : U →ₗ[ℤ] V} {c : T →ₗ[ℤ] W} {d : W →ₗ[ℤ] V}
    (e : ∀ x, g (f x) = k (h x)) (e' : ∀ y, b (a y) = d (c y)) (z : P ⊗[ℤ] T) :
    TensorProduct.map g b (TensorProduct.map f a z) =
      TensorProduct.map k d (TensorProduct.map h c z) := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add, h, k]
  | tmul x y => simp only [map_tmul, e x, e' y]

lemma tensorId {P Q R S : Type}
    [AddCommGroup P] [AddCommGroup Q] [AddCommGroup R] [AddCommGroup S]
    {f : P →ₗ[ℤ] Q} {g : Q →ₗ[ℤ] P} {h : R →ₗ[ℤ] S} {k : S →ₗ[ℤ] R}
    (e : ∀ x, g (f x) = x) (e' : ∀ y, k (h y) = y) (z : P ⊗[ℤ] R) :
    TensorProduct.map g k (TensorProduct.map f h z) = z := by
  induction z using TensorProduct.inductionOn with
  | add _ _ h k => simp only [map_add, h, k]
  | tmul x y => simp only [map_tmul, e x, e' y]

/-- Degreewise tensor product. -/
def tensor (A B : Sim) : Sim where
  X n := A.X n ⊗[ℤ] B.X n
  d n i := TensorProduct.map (A.d n i) (B.d n i)
  s n i := TensorProduct.map (A.s n i) (B.s n i)
  dd n i j hij hj x := tensorSquare (A.dd n i j hij hj) (B.dd n i j hij hj) x
  id0 n i hi x := tensorId (A.id0 n i hi) (B.id0 n i hi) x
  id1 n i hi x := tensorId (A.id1 n i hi) (B.id1 n i hi) x
  lt n i j hij hj x := tensorSquare (A.lt n i j hij hj) (B.lt n i j hij hj) x
  gt n i j hji hi x := tensorSquare (A.gt n i j hji hi) (B.gt n i j hji hi) x

variable {A B C : Sim}

lemma tensor_d (n i : ℕ) (x : A.X (n+1)) (y : B.X (n+1)) :
    (A.tensor B).d n i (x ⊗ₜ[ℤ] y) = (A.d n i x) ⊗ₜ[ℤ] (B.d n i y) := map_tmul ..

def Hom.tensor (f : Hom A B) (C : Sim) : Hom (A.tensor C) (B.tensor C) where
  app n := TensorProduct.map (f.app n) LinearMap.id
  nat n i hi x := tensorSquare (a := LinearMap.id) (d := LinearMap.id)
    (b := C.d n i) (c := C.d n i) (f.nat n i hi) (fun _ => rfl) x

def swap (A B : Sim) : Hom (A.tensor B) (B.tensor A) where
  app n := (TensorProduct.comm ℤ (A.X n) (B.X n)).toLinearMap
  nat n i _ x := by
    change TensorProduct.map (B.d n i) (A.d n i) (TensorProduct.comm ℤ _ _ x) =
      TensorProduct.comm ℤ _ _ (TensorProduct.map (A.d n i) (B.d n i) _)
    induction x using TensorProduct.inductionOn with
    | add _ _ h k => simp only [map_add, h, k]
    | tmul x y => simp

lemma swap_bij (A B : Sim) (n : ℕ) : Function.Bijective ((A.swap B).app n) :=
  (TensorProduct.comm ℤ (A.X n) (B.X n)).bijective

/-- Tensoring a split kernel sequence over the integers. -/
lemma split_tensor {P Q : Type} [AddCommGroup P] [AddCommGroup Q]
    (R : Type) [AddCommGroup R] [Module.Free ℤ Q]
    (f : P →ₗ[ℤ] Q) (hf : Function.Surjective f) :
    let i := TensorProduct.map (LinearMap.ker f).subtype (LinearMap.id : R →ₗ[ℤ] R)
    let p := TensorProduct.map f (LinearMap.id : R →ₗ[ℤ] R)
    Function.Injective i ∧ Function.Surjective p ∧ (∀ x, p x = 0 ↔ ∃ z, i z = x) := by
  intro i p
  obtain ⟨g, hg⟩ := split_surj f hf
  let r : P →ₗ[ℤ] LinearMap.ker f :=
    (LinearMap.id - g.comp f).codRestrict (LinearMap.ker f) (by
      intro x
      change f (x - g (f x)) = 0
      rw [map_sub, hg, sub_self])
  have ri (x : LinearMap.ker f) : r ((LinearMap.ker f).subtype x) = x := by
    apply Subtype.ext
    change x.val - g (f x.val) = x.val
    rw [LinearMap.mem_ker.mp x.property, map_zero, sub_zero]
  let rt := TensorProduct.map r (LinearMap.id : R →ₗ[ℤ] R)
  let gt := TensorProduct.map g (LinearMap.id : R →ₗ[ℤ] R)
  have he (x : P ⊗[ℤ] R) : i (rt x) = x - gt (p x) := by
    induction x using TensorProduct.inductionOn with
    | add x y h k => rw [map_add, map_add, h, k, map_add, map_add]; abel
    | tmul x y =>
      simp only [i, p, gt, rt, map_tmul, LinearMap.id_apply]
      exact TensorProduct.sub_tmul _ _ _
  have hz (x : LinearMap.ker f ⊗[ℤ] R) : p (i x) = 0 := by
    induction x using TensorProduct.inductionOn with
    | add x y h k => rw [map_add, map_add, h, k, zero_add]
    | tmul x y =>
      have hx : f ((LinearMap.ker f).subtype x) = 0 := x.property
      rw [show i = _ from rfl, show p = _ from rfl, map_tmul, map_tmul, hx, zero_tmul]
  refine ⟨Function.LeftInverse.injective (g := rt) ?_,
          Function.RightInverse.surjective (g := gt) ?_, ?_⟩
  · intro x
    exact tensorId ri (fun _ => rfl) x
  · intro x
    exact tensorId hg (fun _ => rfl) x
  · intro x
    constructor
    · intro hx
      exact ⟨rt x, by rw [he, hx, map_zero, sub_zero]⟩
    · rintro ⟨z, rfl⟩
      exact hz z

lemma tensor_short (p : Map A B) (hf : B.IsFree)
    (hs : ∀ n, Function.Surjective (p.app n)) (C : Sim) :
    Short (p.inc.toHom.tensor C) (p.toHom.tensor C) := by
  have H (n : ℕ) := @split_tensor (A.X n) (B.X n) _ _ (C.X n) _ (hf n) (p.app n) (hs n)
  exact ⟨fun n => (H n).1, fun n => (H n).2.1, fun n => (H n).2.2⟩

/-- Pair the homotopy operators with the degeneracies of a second
factor. This gives a homotopy on the degreewise tensor product. -/
def Hty.tensor (H : Hty A B) (C : Sim) : Hty (A.tensor C) (B.tensor C) where
  h n i := TensorProduct.map (H.h n i) (C.s n i)
  mid n i hi x := tensorSquare (H.mid n i hi) (fun y =>
    (C.id1 n i (by omega) y).trans (C.id0 n (i+1) hi y).symm) x
  lt n i j hij hj x := tensorSquare (H.lt n i j hij hj) (C.lt n i j hij hj) x
  gt n i j hji hi x := tensorSquare (H.gt n i j hji hi) (C.gt n i j hji hi) x

lemma Extra.tensor_exact (E : Extra A) (B : Sim) (n : ℕ) : (A.tensor B).ExactAt n := by
  apply (E.homotopy.tensor B).contract
  · intro j x
    change TensorProduct.map (A.d j 0) (B.d j 0)
      (TensorProduct.map (E.homotopy.h j 0) (B.s j 0) x) = 0
    induction x using TensorProduct.inductionOn with
    | add x y h k => rw [map_add, map_add, h, k, zero_add]
    | tmul x y =>
      have hx : A.d j 0 (E.homotopy.h j 0 x) = 0 := E.lo j x
      rw [map_tmul, map_tmul, hx, zero_tmul]
  · intro j x
    exact tensorId (g := A.d j (j+1)) (f := E.homotopy.h j j)
      (E.hi j) (B.id1 j j (by omega)) x

lemma tensor_step {a : ℕ} (hA : A.IsFree) (h0 : A.ExactAt 0)
    (h : (A.loops.tensor B).Vanish a) : (A.tensor B).Vanish (a+1) := by
  intro n hn
  apply (tensor_short A.start hA (A.start_surj h0) B).right (A.pathExtra.tensor_exact B n)
  intro j hj
  exact h j (by omega)

lemma tensor_left {a : ℕ} (hA : A.IsFree) (ha : A.Vanish a) (B : Sim) :
    (A.tensor B).Vanish a := by
  induction a generalizing A with
  | zero => exact vanish_zero _
  | succ a ih =>
    exact tensor_step hA (ha 0 (by omega)) (ih (A.loops_free hA) (A.loops_vanish ha))

lemma tensor_right {b : ℕ} (A : Sim) (hB : B.IsFree) (hb : B.Vanish b) :
    (A.tensor B).Vanish b := by
  intro n hn
  exact (A.swap B).of_bijective (A.swap_bij B) (tensor_left hB hb A n hn)

/-- Connectivity is additive for the degreewise tensor product of
degreewise free simplicial abelian groups. -/
theorem tensor_vanish {a b : ℕ} (hA : A.IsFree) (hB : B.IsFree)
    (ha : A.Vanish a) (hb : B.Vanish b) : (A.tensor B).Vanish (a+b) := by
  induction a generalizing A with
  | zero => rw [zero_add]; exact tensor_right A hB hb
  | succ a ih =>
    rw [Nat.succ_add]
    exact tensor_step hA (ha 0 (by omega)) (ih (A.loops_free hA) (A.loops_vanish ha))

end Sim
end
end XG.Chain
