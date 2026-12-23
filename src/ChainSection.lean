import ChainTags

/-!
The contraction of the augmented row in the resolution by fibres.
Representatives of cosets enter only in this file. No compatibility
between choices in different simplicial degrees is needed.
-/

namespace XG.Chain.Fibre
noncomputable section
open XG.Aug Bar

variable {L Q P : Type} [AddCommGroup L] [Group Q] [Group P]
  {j : Multiplicative L →* Q} {π : Q →* P} {a p : ℕ}

lemma depth_inj {c : ℕ} (h : Depth j c) : Function.Injective j := by
  intro x y he
  apply mul_inv_eq_one.mp
  apply h.separated
  rw [map_mul, map_inv, he, mul_inv_cancel, diff_one]
  exact Submodule.zero_mem _

structure Split (j : Multiplicative L →* Q) (π : Q →* P) where
  e : Exact j π
  inj : Function.Injective j
  base : P → Q
  sectionP : ∀ b, π (base b) = b
  tw : Q → L
  recon : ∀ q, base (π q) * j (Multiplicative.ofAdd (tw q)) = q

def split (e : Exact j π) (inj : Function.Injective j) : Split j π := by
  choose b hb using e.surj
  have ex (q : Q) : ∃ l : L, b (π q) * j (Multiplicative.ofAdd l) = q := by
    obtain ⟨l, hl⟩ := (e.ker ((b (π q))⁻¹ * q)).mp (by
      rw [map_mul, map_inv, hb, inv_mul_cancel])
    exact ⟨l.toAdd, by rw [ofAdd_toAdd, hl, mul_inv_cancel_left]⟩
  choose t ht using ex
  exact ⟨e, inj, b, hb, t, ht⟩

namespace Split

variable (b : Split j π)

include b in
lemma right (q : Q) (l : L) : π (q * j (Multiplicative.ofAdd l)) = π q := by
  rw [map_mul, b.e.kill, mul_one]

lemma twist (q : Q) (l : L) : b.tw (q * j (Multiplicative.ofAdd l)) = b.tw q + l := by
  apply Multiplicative.ofAdd.injective
  apply b.inj
  apply mul_left_cancel (a := b.base (π q))
  rw [ofAdd_add, map_mul, ← mul_assoc, b.recon]
  exact (by simpa only [b.right] using b.recon (q * j (Multiplicative.ofAdd l)))

def insert (a p : ℕ) : Cell L Q a p →ₗ[ℤ] Cell L Q a (p+1) :=
  byTag fun q v => (tag a (b.base (π q)) (push (b.tw q) v)).comp (turn a (b.tw q))

lemma insert_tag (q : Q) (v : Word L p) (x : M L a) :
    b.insert a p (tag a q v x) =
      tag a (b.base (π q)) (push (b.tw q) v) (turn a (b.tw q) x) :=
  byTag_apply (fun q v => (tag a (b.base (π q)) (push (b.tw q) v)).comp
    (turn a (b.tw q))) q v x

lemma head (x : Cell L Q a p) : side j a p 0 (b.insert a p x) = x := by
  induction x using tag_induction with
  | add x y h k => rw [map_add, map_add, h, k]
  | one q v w =>
    rw [b.insert_tag, side_tag, lead_push, cut_push_zero, b.recon, turn_add,
        neg_add_cancel, turn_zero]

lemma next (i : ℕ) (x : Cell L Q a (p+1)) :
    side j a (p+1) (i+1) (b.insert a (p+1) x) =
      b.insert a p (side j a p i x) := by
  induction x using tag_induction with
  | add x y h k => rw [map_add, map_add, h, k, map_add, map_add]
  | one q v w =>
    rw [b.insert_tag, side_tag, side_tag, b.insert_tag, cut_push, b.right, b.twist,
        turn_add (b.tw q + lead p i v), add_neg_cancel_right,
        show lead (p+1) (i+1) (push (b.tw q) v) = 0 by simp [lead],
        neg_zero, turn_zero, ofAdd_zero, map_one, mul_one]

section Back

variable [Module.Free ℤ L]

local instance retractFree (a : ℕ) :
    Module.Free ℤ (Tr (Multiplicative L) a) :=
  @freeTr_comm (Multiplicative L) _ (by exact (inferInstance : Module.Free ℤ L)) a

/-- An additive retraction onto a power of the augmentation ideal.
It is used solely to define a linear map on the ambient group ring. -/
def ret (L : Type) [AddCommGroup L] [Module.Free ℤ L] (a : ℕ) :
    ZR (Multiplicative L) →ₗ[ℤ] M L a := retreat (fil (Multiplicative L) a)

lemma ret_turn (l : L) (x : M L a) :
    ret L a (atom (Multiplicative.ofAdd l) * x.val) = turn a l x :=
  retreat_sub _ (turn a l x)

def back (a : ℕ) : ZR Q →ₗ[ℤ] Cell L Q a 0 :=
  extend (fun q => tag a (b.base (π q)) 0 (ret L a (atom (Multiplicative.ofAdd (b.tw q)))))

lemma back_mul (q : Q) (w : ZR (Multiplicative L)) :
    b.back a (atom q * rmap j w) =
      tag a (b.base (π q)) 0 (ret L a (atom (Multiplicative.ofAdd (b.tw q)) * w)) := by
  induction w using atom_induction with
  | zero => simp
  | add x y h k => rw [map_add, mul_add, map_add, h, k, mul_add, map_add, map_add]
  | smul c x h =>
    rw [map_smul, mul_smul_comm, map_smul, h, mul_smul_comm, map_smul, map_smul]
  | basis l =>
    rw [rmap_atom, ← atom_mul, back, extend_atom]
    change tag a (b.base (π (q * j (Multiplicative.ofAdd l.toAdd)))) 0
      (ret L a (atom (Multiplicative.ofAdd (b.tw (q * j (Multiplicative.ofAdd l.toAdd)))))) = _
    rw [b.right, b.twist, ofAdd_add, ofAdd_toAdd, atom_mul]

lemma edge_eq (x : Cell L Q a 0) :
    side j a 0 1 (b.insert a 0 x) = b.back a (sum j a x).val := by
  induction x using tag_induction with
  | add x y h k =>
    rw [map_add, map_add, h, k, map_add, Submodule.coe_add, map_add]
  | one q v w =>
    rw [b.insert_tag, side_tag, sum_tag_coe, b.back_mul, ret_turn,
        show lead 0 1 (push (b.tw q) v) = 0 by simp [lead],
        neg_zero, turn_zero, ofAdd_zero, map_one, mul_one]
    rw [Subsingleton.elim (cut 0 1 (push (b.tw q) v)) 0]

include b in
lemma edge (x : Cell L Q a 0) (hx : sum j a x = 0) :
    side j a 0 1 (b.insert a 0 x) = 0 := by
  rw [b.edge_eq, hx, Submodule.coe_zero, map_zero]

end Back
end Split
end
end XG.Chain.Fibre
