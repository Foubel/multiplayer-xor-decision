import ChainProduct
import ChainResolution

/-!
The nerve of an additive surjection. A horizontal simplex consists of
a starting point and a word of increments in the kernel. A splitting
in a single degree gives a horizontal contraction there.
-/

namespace XG.Chain
noncomputable section

namespace GFun
variable (T : GFun) {M N P Q : Type}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]

abbrev onAb (M : Type) [AddCommGroup M] := T.F (Multiplicative M)
def lin (f : M →ₗ[ℤ] N) : T.onAb M →ₗ[ℤ] T.onAb N := T.map (mulMap f)

lemma lin_square {f : M →ₗ[ℤ] N} {g : N →ₗ[ℤ] P} {h : M →ₗ[ℤ] Q} {k : Q →ₗ[ℤ] P}
    (e : ∀ x, g (f x) = k (h x)) (x : T.onAb M) :
    T.lin g (T.lin f x) = T.lin k (T.lin h x) :=
  T.square (f := mulMap f) (g := mulMap g) (h := mulMap h) (k := mulMap k)
    (fun x => congrArg Multiplicative.ofAdd (e x.toAdd)) x

lemma lin_retract {f : M →ₗ[ℤ] N} {g : N →ₗ[ℤ] M} (e : ∀ x, g (f x) = x)
    (x : T.onAb M) : T.lin g (T.lin f x) = x :=
  T.retract (f := mulMap f) (g := mulMap g)
    (fun x => congrArg Multiplicative.ofAdd (e x.toAdd)) x

lemma lin_pair {f h : M →ₗ[ℤ] N} {g : N →ₗ[ℤ] P}
    (e : ∀ x, g (f x) = g (h x)) (x : T.onAb M) :
    T.lin g (T.lin f x) = T.lin g (T.lin h x) := T.lin_square e x

end GFun

namespace Nerve
open Bar

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

abbrev Cells (p : M →ₗ[ℤ] N) (t : ℕ) := M × Word (LinearMap.ker p) t

variable (p : M →ₗ[ℤ] N)

def aug : Cells p 0 →ₗ[ℤ] N := p.comp (LinearMap.fst _ _ _)

def face (t i : ℕ) : Cells p (t+1) →ₗ[ℤ] Cells p t :=
  let v : Cells p (t+1) →ₗ[ℤ] Word (LinearMap.ker p) (t+1) := LinearMap.snd _ _ _
  (LinearMap.fst _ _ _ + (LinearMap.ker p).subtype.comp ((headMap _ t i).comp v)).prod
    ((d _ t i).comp v)

lemma face_apply (t i : ℕ) (u : Cells p (t+1)) :
    face p t i u = (u.1 + (lead t i u.2).val, cut t i u.2) := rfl

lemma aug_face (u : Cells p 1) (i : ℕ) : aug p (face p 0 i u) = p u.1 := by
  change p (u.1 + (lead 0 i u.2).val) = p u.1
  rw [map_add, LinearMap.mem_ker.mp (lead 0 i u.2).property, add_zero]

lemma face_dd (t i j : ℕ) (hi : i ≤ j) (hj : j ≤ t+1) (u : Cells p (t+2)) :
    face p t i (face p (t+1) (j+1) u) = face p t j (face p (t+1) i u) := by
  simp only [face_apply, Prod.mk.injEq, add_assoc, dd t i j hi hj, and_true]
  exact congrArg (fun z : LinearMap.ker p => u.1 + z.val) (lead_dd t i j hi u.2)

variable (b : N →ₗ[ℤ] M) (hb : ∀ x, p (b x) = x)
include hb

def err (hb : ∀ x, p (b x) = x) : M →ₗ[ℤ] LinearMap.ker p :=
  (LinearMap.id - b.comp p).codRestrict _ (by
    intro x
    change p (x - b (p x)) = 0
    rw [map_sub, hb, sub_self])

def ins (hb : ∀ x, p (b x) = x) (t : ℕ) : Cells p t →ₗ[ℤ] Cells p (t+1) :=
  let u : Cells p t →ₗ[ℤ] M := LinearMap.fst _ _ _
  (b.comp (p.comp u)).prod
    ((pushMap _ t).comp (((err p b hb).comp u).prod (LinearMap.snd _ _ _)))

lemma ins_apply (t : ℕ) (u : Cells p t) :
    ins p b hb t u = (b (p u.1), push (err p b hb u.1) u.2) := rfl

lemma ins_first (t : ℕ) (u : Cells p t) : face p t 0 (ins p b hb t u) = u := by
  rw [ins_apply, face_apply, lead_push, cut_push_zero]
  change (b (p u.1) + (u.1 - b (p u.1)), u.2) = u
  rw [add_sub_cancel]

def sec : N →ₗ[ℤ] Cells p 0 := b.prod 0

lemma ins_edge (u : Cells p 0) : face p 0 1 (ins p b hb 0 u) = sec p b (aug p u) := by
  apply Prod.ext
  · rw [ins_apply, face_apply]
    change b (p u.1) + 0 = b (p u.1)
    exact add_zero _
  · exact Subsingleton.elim _ _

lemma ins_next (t i : ℕ) (u : Cells p (t+1)) :
    face p (t+1) (i+1) (ins p b hb (t+1) u) = ins p b hb t (face p t i u) := by
  rw [ins_apply, face_apply, face_apply, ins_apply, cut_push]
  let a := lead t i u.2
  have he : p (u.1 + a.val) = p u.1 := by
    rw [map_add, LinearMap.mem_ker.mp a.property, add_zero]
  have herr : err p b hb (u.1 + a.val) = err p b hb u.1 + a := by
    apply Subtype.ext
    change u.1 + a.val - b (p (u.1 + a.val)) = u.1 - b (p u.1) + a.val
    rw [he]
    abel
  change (b (p u.1) + 0, push (err p b hb u.1 + a) (cut t i u.2)) =
    (b (p (u.1 + a.val)), push (err p b hb (u.1 + a.val)) (cut t i u.2))
  rw [add_zero, he, herr]

end Nerve
end
end XG.Chain
