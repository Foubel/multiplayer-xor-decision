import ChainSection
import ChainProduct
import ChainResolution
import AugNatural

/-!
Extensions in simplicial groups and the associated simplicial
submodules. The layer is written additively. The two ambient groups
can be noncommutative.
-/

namespace XG.Chain
noncomputable section
open XG.Aug

/-- A degreewise exact extension whose kernel has prescribed
augmentation depth and is separated by the next power. -/
structure Ext (L : Sim) (Q P : GS) (c : ℕ) where
  j : GS.Map L.mul Q
  π : GS.Map Q P
  seq : ∀ n, Exact (j.app n) (π.app n)
  depth : ∀ n, Depth (j.app n) c

namespace Ext

variable {L : Sim} {Q P : GS} {c : ℕ} (E : Ext L Q P c)

lemma d_square (n i : ℕ) (hi : i ≤ n+1) :
    Square (E.j.app (n+1)) (E.π.app (n+1)) (E.j.app n) (E.π.app n)
      (L.mul.d n i) (Q.d n i) (P.d n i) where
  left := MonoidHom.ext (E.j.nat n i hi)
  right := MonoidHom.ext (E.π.nat n i hi)

lemma s_square (n i : ℕ) (hi : i ≤ n) :
    Square (E.j.app n) (E.π.app n) (E.j.app (n+1)) (E.π.app (n+1))
      (L.mul.s n i) (Q.s n i) (P.s n i) where
  left := MonoidHom.ext (E.j.deg n i hi)
  right := MonoidHom.ext (E.π.deg n i hi)

/-- The last term of the finite filtration. -/
def term (a : ℕ) : Sim := Q.algebra.sub (fun n => Kpow (E.j.app n) a)
  (fun n i hi _ hx => (E.d_square n i hi).k_mem hx)
  (fun n i hi _ hx => (E.s_square n i hi).k_mem hx)

def termInc (a : ℕ) : Sim.Map (E.term a) Q.algebra :=
  Q.algebra.subInc (fun n => Kpow (E.j.app n) a)
    (fun n i hi _ hx => (E.d_square n i hi).k_mem hx)
    (fun n i hi _ hx => (E.s_square n i hi).k_mem hx)

lemma term_face (a n i : ℕ) (hi : i ≤ n+1) (x : (E.term a).X (n+1)) :
    ((E.term a).d n i x).val = rmap (Q.d n i) x.val :=
  ((E.termInc a).nat n i hi x).symm

/-- Intersection of the two decreasing filtrations. -/
def layer (a m : ℕ) : Sim :=
  Q.algebra.sub (fun n => inside (E.j.app n) a m)
    (fun n i hi _ hx => (E.d_square n i hi).inside_mem hx)
    (fun n i hi _ hx => (E.s_square n i hi).inside_mem hx)

def layerInc (a m : ℕ) : Sim.Map (E.layer a m) Q.algebra :=
  Q.algebra.subInc (fun n => inside (E.j.app n) a m)
    (fun n i hi _ hx => (E.d_square n i hi).inside_mem hx)
    (fun n i hi _ hx => (E.s_square n i hi).inside_mem hx)

lemma layer_face (a m n i : ℕ) (hi : i ≤ n+1) (x : (E.layer a m).X (n+1)) :
    ((E.layer a m).d n i x).val = rmap (Q.d n i) x.val :=
  ((E.layerInc a m).nat n i hi x).symm

end Ext

namespace Fibre
open Bar

variable {L L' Q Q' : Type} [AddCommGroup L] [AddCommGroup L'] [Group Q] [Group Q']
  {j : Multiplicative L →* Q} {j' : Multiplicative L' →* Q'} {a p : ℕ}

def reindex (f : L →ₗ[ℤ] L') (g : Q →* Q') (p : ℕ) : Idx L Q p →* Idx L' Q' p :=
  g.prodMap (mulMap (act f p))

def vertical (f : L →ₗ[ℤ] L') (g : Q →* Q') (a p : ℕ) :
    Cell L Q a p →ₗ[ℤ] Cell L' Q' a p :=
  TensorProduct.map (rmap (reindex f g p)).toLinearMap (linFil (mulMap f) a)

variable (f : L →ₗ[ℤ] L') (g : Q →* Q')
  (e : g.comp j = j'.comp (mulMap f))

lemma vertical_tag (q : Q) (v : Word L p) (x : M L a) :
    vertical f g a p (tag a q v x) =
      tag a (g q) (act f p v) (linFil (mulMap f) a x) := by
  erw [vertical, tag_apply, TensorProduct.map_tmul, AlgHom.toLinearMap_apply, rmap_atom]
  rfl

lemma turn_nat (l : L) (x : M L a) :
    linFil (mulMap f) a (turn a l x) =
      turn a (f l) (linFil (mulMap f) a x) := by
  apply Subtype.ext
  rw [linFil_coe, turn_coe, turn_coe, linFil_coe, map_mul, rmap_atom]
  rfl

include e
lemma side_nat (i : ℕ) (x : Cell L Q a (p+1)) :
    vertical f g a p (side j a p i x) =
      side j' a p i (vertical f g a (p+1) x) := by
  induction x using tag_induction with
  | add x y h k => rw [map_add, map_add, h, k, map_add, map_add]
  | one q v w =>
    have he (l : L) : g (j (Multiplicative.ofAdd l)) = j' (Multiplicative.ofAdd (f l)) :=
      DFunLike.congr_fun e (Multiplicative.ofAdd l)
    rw [side_tag, vertical_tag, vertical_tag, side_tag, cut_act, lead_act, turn_nat,
        map_neg, map_mul, he]

lemma sum_nat (x : Cell L Q a 0) :
    rmap g (sum j a x).val = (sum j' a (vertical f g a 0 x)).val := by
  induction x using tag_induction with
  | add x y h k =>
    rw [map_add, Submodule.coe_add, map_add, h, k, map_add, map_add, Submodule.coe_add]
  | one q v w =>
    rw [sum_tag_coe, vertical_tag, sum_tag_coe, linFil_coe, map_mul, rmap_atom,
        rmap_comp_apply, e, rmap_comp_apply]

end Fibre
end
end XG.Chain
