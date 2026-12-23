import AugIntegral
import ChainGroup

/-! Quotients de dimension et couches successives comme groupes simpliciaux. -/

namespace XG.Aug
noncomputable section
open XG.Chain

variable {G H K D : Type} [Group G] [Group H] [Group K] [Group D]

theorem dim_square (c : ℕ) {f : G →* H} {g : H →* K} {h : G →* D} {k : D →* K}
    (e : ∀ x, g (f x) = k (h x)) (x : Dim G c) :
    dimMap g c (dimMap f c x) = dimMap k c (dimMap h c x) := by
  obtain ⟨x, rfl⟩ := dimProj_surj G c x
  rw [dimMap_proj, dimMap_proj, dimMap_proj, dimMap_proj, e]

theorem dim_retract (c : ℕ) {f : G →* H} {g : H →* G} (e : ∀ x, g (f x) = x)
    (x : Dim G c) : dimMap g c (dimMap f c x) = x := by
  obtain ⟨x, rfl⟩ := dimProj_surj G c x
  rw [dimMap_proj, dimMap_proj, e]

theorem layer_square_apply (c : ℕ) {f : G →* H} {g : H →* K} {h : G →* D} {k : D →* K}
    (e : ∀ x, g (f x) = k (h x)) (x : Layer G c) :
    layerMap g c (layerMap f c x) = layerMap k c (layerMap h c x) :=
  inc_injective K c (dim_square (c+1) e (inc G c x))

theorem layer_retract (c : ℕ) {f : G →* H} {g : H →* G} (e : ∀ x, g (f x) = x)
    (x : Layer G c) : layerMap g c (layerMap f c x) = x :=
  inc_injective G c (dim_retract (c+1) e (inc G c x))

def dimGS (A : GS) (c : ℕ) : GS where
  G n := Dim (A.G n) c
  d n i := dimMap (A.d n i) c
  s n i := dimMap (A.s n i) c
  dd n i j hi hj := dim_square c (A.dd n i j hi hj)
  id0 n i hi := dim_retract c (A.id0 n i hi)
  id1 n i hi := dim_retract c (A.id1 n i hi)
  lt n i j hi hj := dim_square c (A.lt n i j hi hj)
  gt n i j hj hi := dim_square c (A.gt n i j hj hi)

def layerGS (A : GS) (c : ℕ) : GS where
  G n := Layer (A.G n) c
  d n i := layerMap (A.d n i) c
  s n i := layerMap (A.s n i) c
  dd n i j hi hj := layer_square_apply c (A.dd n i j hi hj)
  id0 n i hi := layer_retract c (A.id0 n i hi)
  id1 n i hi := layer_retract c (A.id1 n i hi)
  lt n i j hi hj := layer_square_apply c (A.lt n i j hi hj)
  gt n i j hj hi := layer_square_apply c (A.gt n i j hj hi)

def projGS (A : GS) (c : ℕ) : GS.Map A (dimGS A c) where
  app n := dimProj (A.G n) c
  nat _ _ _ _ := rfl
  deg _ _ _ _ := rfl

def incGS (A : GS) (c : ℕ) : GS.Map (layerGS A c) (dimGS A (c+1)) where
  app n := inc (A.G n) c
  nat _ _ _ _ := rfl
  deg _ _ _ _ := rfl

def descendGS (A : GS) (c : ℕ) : GS.Map (dimGS A (c+1)) (dimGS A c) where
  app n := descend (A.G n) c
  nat n i _ := descend_natural (A.d n i) c
  deg n i _ := descend_natural (A.s n i) c

/-- Borne d'homologie requise pour le raccord à la suite de Fox. -/
def HDim (A : GS) : Prop :=
  ∀ c m i : ℕ, c*i < m → ((dimGS A c).powers m).ExactAt i

end
end XG.Aug
