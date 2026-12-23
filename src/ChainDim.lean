import ChainA1
import AugGS
import ConeDepth

/-!
The integral homology estimate for all dimension quotients. The
abelian layers are free by the embedding in the integral truncation,
and connected by lifting the edge homomorphism in degree zero.
-/

namespace XG.Chain
noncomputable section
open XG.Aug

/-- Additive presentation of the central layer. Here c is the index
of the lower of the two dimension quotients. -/
def layer (A : GS) (c : ℕ) : Sim where
  X n := Additive (Layer (A.G n) c)
  d n i := (layerMap (A.d n i) c).toAdditive.toIntLinearMap
  s n i := (layerMap (A.s n i) c).toAdditive.toIntLinearMap
  dd n i j hi hj x := congrArg Additive.ofMul (layer_square_apply c (A.dd n i j hi hj) x.toMul)
  id0 n i hi x := congrArg Additive.ofMul (layer_retract c (A.id0 n i hi) x.toMul)
  id1 n i hi x := congrArg Additive.ofMul (layer_retract c (A.id1 n i hi) x.toMul)
  lt n i j hi hj x := congrArg Additive.ofMul (layer_square_apply c (A.lt n i j hi hj) x.toMul)
  gt n i j hj hi x := congrArg Additive.ofMul (layer_square_apply c (A.gt n i j hj hi) x.toMul)

def layerExt (A : GS) (c : ℕ) : Ext (layer A c) (dimGS A (c+1)) (dimGS A c) (c+1) where
  j := {
    app n := inc (A.G n) c
    nat _ _ _ _ := rfl
    deg _ _ _ _ := rfl }
  π := descendGS A c
  seq n := layer_exact (A.G n) c
  depth n := layer_depth (A.G n) c

lemma dim_base (A : GS) : (dimGS A 0).Bound 0 := by
  intro m i hi x _
  have hx : x.val ∈ fil (Dim (A.G i) 0) m := x.property
  rw [dimZero_fil _ (show 0 < m by omega)] at hx
  have he : x = 0 := Subtype.ext hx
  exact ⟨0, by rw [he, map_zero]⟩

variable {B : ℕ → Type} [∀ n, Group (B n)] (F : SimpOps B)

lemma layer_connected [IsFreeGroup (B 0)] (c : ℕ) :
    (layer (ofOps F) c).ExactAt 0 := by
  intro x _
  let u : Layer (B 0) c := Additive.toMul x
  obtain ⟨g, hg, he⟩ := layer_rep u
  obtain ⟨T, ht, ht'⟩ := F.edgeHom
  have hT : dimProj (B 1) (c+1) (T g) ∈ (descend (B 1) c).ker := by
    rw [MonoidHom.mem_ker, descend_proj, dimProj_one]
    exact delta_map T (show g ∈ delta (B 0) (c+1) from hg)
  let e : Layer (B 1) c := ⟨dimProj (B 1) (c+1) (T g), hT⟩
  have h0 : layerMap (F.d 0 0) c e = 1 := by
    apply inc_injective (B 0) c
    rw [inc_map, map_one]
    change dimProj (B 0) (c+1) (F.d 0 0 (T g)) = 1
    rw [ht, map_one]
  have h1 : layerMap (F.d 0 1) c e = u := by
    apply inc_injective (B 0) c
    rw [inc_map]
    change dimProj (B 0) (c+1) (F.d 0 1 (T g)) = inc (B 0) c u
    rw [ht', he]
  let z : (layer (ofOps F) c).X 1 := Additive.ofMul e
  have dz : (layer (ofOps F) c).d 0 0 z = 0 := congrArg Additive.ofMul h0
  have ez : (layer (ofOps F) c).d 0 1 z = x := congrArg Additive.ofMul h1
  exact ⟨-z, by rw [map_neg, Sim.bd_zero, dz, ez, zero_sub, neg_neg]⟩

/-- For every connected, degreewise free simplicial group, the
homology of I(G/Δ_{c+1})ᵐ vanishes in degree i whenever c*i < m. -/
theorem hdim [∀ n, IsFreeGroup (B n)] : HDim (ofOps F) := by
  intro c
  change (dimGS (ofOps F) c).Bound c
  induction c with
  | zero => exact dim_base _
  | succ c ih =>
    have hf : (layer (ofOps F) c).IsFree := fun n => freeLayer (B n) c
    have ht : Ext.FreeTr (dimGS (ofOps F) c) :=
      fun n r _ => freeTr_dim (B n) c r
    exact (layerExt (ofOps F) c).bound hf ht (Nat.succ_pos c)
      (a1 _ hf (layer_connected F c)) (ih.weaken (Nat.le_succ _))

end
end XG.Chain
