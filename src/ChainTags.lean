import ChainWord
import AugFree

/-!
Coordinate model of the resolution by fibres. A tag consists of a
starting group element and successive increments in the kernel.
The coefficient records the element of the augmentation power relative
to that starting point.
-/

namespace XG.Chain.Fibre
noncomputable section
open scoped TensorProduct
open XG.Aug Bar

abbrev M (L : Type) [AddCommGroup L] (a : ℕ) := ↥(fil (Multiplicative L) a)
abbrev Idx (L Q : Type) (p : ℕ) := Q × Multiplicative (Word L p)
abbrev Cell (L Q : Type) [AddCommGroup L] [Group Q] (a p : ℕ) :=
  ZR (Idx L Q p) ⊗[ℤ] M L a

variable {L Q P : Type} [AddCommGroup L] [Group Q] [Group P]
  {a p : ℕ}

def tag (a : ℕ) (q : Q) (v : Word L p) : M L a →ₗ[ℤ] Cell L Q a p :=
  TensorProduct.mk ℤ _ _ (atom (q, Multiplicative.ofAdd v))

lemma tag_apply (q : Q) (v : Word L p) (x : M L a) :
    tag a q v x = atom (q, Multiplicative.ofAdd v) ⊗ₜ[ℤ] x := rfl

variable {V : Type} [AddCommGroup V]

def byTag (f : Q → Word L p → M L a →ₗ[ℤ] V) : Cell L Q a p →ₗ[ℤ] V :=
  TensorProduct.lift (extend fun t : Idx L Q p => f t.1 t.2.toAdd)

lemma byTag_apply (f : Q → Word L p → M L a →ₗ[ℤ] V)
    (q : Q) (v : Word L p) (x : M L a) : byTag f (tag a q v x) = f q v x := by
  erw [byTag, tag_apply, TensorProduct.lift.tmul, extend_atom]
  rfl

@[elab_as_elim]
lemma tag_induction {C : Cell L Q a p → Prop} (x : Cell L Q a p)
    (one : ∀ q v w, C (tag a q v w)) (add : ∀ u v, C u → C v → C (u+v)) : C x := by
  induction x using TensorProduct.inductionOn with
  | add x y h k => exact add _ _ h k
  | tmul x y =>
    induction x using atom_induction generalizing y with
    | zero =>
      rw [TensorProduct.zero_tmul, ← map_zero (tag a (1 : Q) (0 : Word L p))]
      exact one _ _ _
    | add x z h k => rw [TensorProduct.add_tmul]; exact add _ _ (h _) (k _)
    | smul c x h =>
      rw [TensorProduct.smul_tmul]
      exact h _
    | basis t => exact one t.1 t.2.toAdd y

/-- Left translation of a coefficient by a kernel element. -/
def turn (a : ℕ) (l : L) : M L a →ₗ[ℤ] M L a :=
  ((LinearMap.mulLeft ℤ (atom (Multiplicative.ofAdd l))).comp
    (fil (Multiplicative L) a).subtype).codRestrict _ (fun x => fil_left _ x.property)

lemma turn_coe (l : L) (x : M L a) :
    (turn a l x).val = atom (Multiplicative.ofAdd l) * x.val := rfl

lemma turn_add (l k : L) (x : M L a) :
    turn a l (turn a k x) = turn a (l+k) x := by
  apply Subtype.ext
  rw [turn_coe, turn_coe, turn_coe, ofAdd_add, atom_mul, mul_assoc]

@[simp] lemma turn_zero (x : M L a) : turn a (0 : L) x = x := by
  apply Subtype.ext
  rw [turn_coe, ofAdd_zero, atom_one, one_mul]

variable (j : Multiplicative L →* Q)

def side (a p i : ℕ) : Cell L Q a (p+1) →ₗ[ℤ] Cell L Q a p :=
  byTag fun q v =>
    let t := lead p i v
    (tag a (q * j (Multiplicative.ofAdd t)) (cut p i v)).comp (turn a (-t))

lemma side_tag (i : ℕ) (q : Q) (v : Word L (p+1)) (x : M L a) :
    side j a p i (tag a q v x) =
      tag a (q * j (Multiplicative.ofAdd (lead p i v))) (cut p i v) (turn a (-lead p i v) x) :=
  byTag_apply _ q v x

lemma step (q : Q) (l k : L) :
    q * j (Multiplicative.ofAdd l) * j (Multiplicative.ofAdd k) =
    q * j (Multiplicative.ofAdd (l+k)) := by
  rw [mul_assoc, ofAdd_add, map_mul]

lemma side_dd (i k : ℕ) (hi : i ≤ k) (hk : k ≤ p+1) (x : Cell L Q a (p+2)) :
    side j a p i (side j a (p+1) (k+1) x) =
      side j a p k (side j a (p+1) i x) := by
  induction x using tag_induction with
  | add x y h k => rw [map_add, map_add, h, k, map_add, map_add]
  | one q v w =>
    rw [side_tag, side_tag, side_tag, side_tag, step, step, turn_add, turn_add,
        ← neg_add_rev, ← neg_add_rev, lead_dd p i k hi, dd p i k hi hk]

/-- Return a tagged coefficient to the ambient group ring. -/
def place (a : ℕ) (q : Q) : M L a →ₗ[ℤ] Kpow j a :=
  ((LinearMap.mulLeft ℤ (atom q)).comp ((rmap j).toLinearMap.comp
    (fil (Multiplicative L) a).subtype)).codRestrict _ (fun x => kprod j _ x.property)

def sum (a : ℕ) : Cell L Q a 0 →ₗ[ℤ] Kpow j a := byTag (fun q _ => place j a q)

lemma sum_tag (q : Q) (v : Word L 0) (x : M L a) :
    sum j a (tag a q v x) = place j a q x := byTag_apply (fun q _ => place j a q) q v x

lemma place_coe (q : Q) (x : M L a) :
    (place j a q x).val = atom q * rmap j x := rfl

lemma sum_tag_coe (q : Q) (v : Word L 0) (x : M L a) :
    (sum j a (tag a q v x)).val = atom q * rmap j x := by rw [sum_tag]; rfl

lemma sum_surj (a : ℕ) : Function.Surjective (sum j a) := by
  let V := (LinearMap.range (sum j a)).map (Kpow j a).subtype
  have he (z : ZR Q) (hz : z ∈ Kpow j a) : z ∈ V := by
    refine k_induction (C := fun z => z ∈ V) hz ?_ (fun _ _ => V.add_mem)
    intro w x hx
    induction w using atom_induction with
    | zero => rw [zero_mul]; exact V.zero_mem
    | add u v hu hv => rw [add_mul]; exact V.add_mem hu hv
    | smul c u hu => rw [smul_mul_assoc]; exact V.smul_mem _ hu
    | basis q =>
      let y : M L a := ⟨x, hx⟩
      exact ⟨place j a q y, ⟨tag a q 0 y, sum_tag j _ _ _⟩, rfl⟩
  intro x
  obtain ⟨y, ⟨z, rfl⟩, hy⟩ := Submodule.mem_map.mp (he _ x.property)
  exact ⟨z, Subtype.ext hy⟩

lemma sum_side (i : ℕ) (q : Q) (v : Word L 1) (x : M L a) :
    sum j a (side j a 0 i (tag a q v x)) = place j a q x := by
  apply Subtype.ext
  rw [side_tag, sum_tag_coe, place_coe, turn_coe, map_mul, rmap_atom, atom_mul,
      mul_assoc, ← mul_assoc (atom (j _)), ← atom_mul, ← map_mul, ← ofAdd_add,
      add_neg_cancel, ofAdd_zero, map_one, atom_one, one_mul]

lemma sum_join (x : Cell L Q a 1) :
    sum j a (side j a 0 0 x) = sum j a (side j a 0 1 x) := by
  induction x using tag_induction with
  | add x y h k => rw [map_add, map_add, h, k, map_add, map_add]
  | one q v w => rw [sum_side, sum_side]

end
end XG.Chain.Fibre
