import ChainTensor
import AugN2
import ConeDef

/-!
Applying group functors degree by degree. The functorial arguments
include the alternating differential and the prism calculation.
-/

namespace XG.Chain
noncomputable section
open XG.Aug

/-- A simplicial group, without a connectivity requirement. -/
structure GS where
  G : ℕ → Type
  [grp : ∀ n, Group (G n)]
  d : ∀ n, ℕ → G (n+1) →* G n
  s : ∀ n, ℕ → G n →* G (n+1)
  dd : ∀ n i j, i ≤ j → j ≤ n+1 → ∀ u,
    d n i (d (n+1) (j+1) u) = d n j (d (n+1) i u)
  id0 : ∀ n j, j ≤ n → ∀ u, d n j (s n j u) = u
  id1 : ∀ n j, j ≤ n → ∀ u, d n (j+1) (s n j u) = u
  lt : ∀ n i j, i < j → j ≤ n+1 → ∀ u,
    d (n+1) i (s (n+1) j u) = s n (j-1) (d n i u)
  gt : ∀ n i j, j < i → i ≤ n+1 → ∀ u,
    d (n+1) (i+1) (s (n+1) j u) = s n j (d n i u)

attribute [instance] GS.grp

structure GS.Hom (A B : GS) where
  app : ∀ n, A.G n →* B.G n
  nat : ∀ n i, i ≤ n+1 → ∀ x, B.d n i (app (n+1) x) = app n (A.d n i x)

/-- A simplicial map also commutes with degeneracies. -/
structure GS.Map (A B : GS) extends GS.Hom A B where
  deg : ∀ n i, i ≤ n → ∀ x, B.s n i (app n x) = app (n+1) (A.s n i x)

def ofOps {B : ℕ → Type} [∀ n, Group (B n)] (F : SimpOps B) : GS where
  G := B
  d := F.d
  s := F.s
  dd := F.dd
  id0 := F.id0
  id1 := F.id1
  lt := F.lt
  gt := F.gt

/-- A functor from groups to abelian groups. -/
structure GFun where
  F : ∀ (G : Type) [Group G], Type
  [grp : ∀ (G : Type) [Group G], AddCommGroup (F G)]
  map : ∀ {G H : Type} [Group G] [Group H], (G →* H) → F G →ₗ[ℤ] F H
  id : ∀ {G : Type} [Group G] (x : F G), map (MonoidHom.id G) x = x
  comp : ∀ {G H K : Type} [Group G] [Group H] [Group K] (f : G →* H) (g : H →* K) x,
    map g (map f x) = map (g.comp f) x

attribute [instance] GFun.grp

namespace GFun

variable (T : GFun) {G H K L : Type} [Group G] [Group H] [Group K] [Group L]

lemma square {f : G →* H} {g : H →* K} {h : G →* L} {k : L →* K}
    (e : ∀ x, g (f x) = k (h x)) (x : T.F G) :
    T.map g (T.map f x) = T.map k (T.map h x) := by
  rw [T.comp, T.comp, show g.comp f = k.comp h from MonoidHom.ext e]

lemma retract {f : G →* H} {g : H →* G} (e : ∀ x, g (f x) = x) (x : T.F G) :
    T.map g (T.map f x) = x := by
  rw [T.comp, show g.comp f = MonoidHom.id _ from MonoidHom.ext e, T.id]

def apply (A : GS) : Sim where
  X n := T.F (A.G n)
  d n i := T.map (A.d n i)
  s n i := T.map (A.s n i)
  dd n i j hi hj := T.square (A.dd n i j hi hj)
  id0 n i hi := T.retract (A.id0 n i hi)
  id1 n i hi := T.retract (A.id1 n i hi)
  lt n i j hi hj := T.square (A.lt n i j hi hj)
  gt n i j hj hi := T.square (A.gt n i j hj hi)

variable {A B : GS}

def onHom (f : GS.Hom A B) : Sim.Hom (T.apply A) (T.apply B) where
  app n := T.map (f.app n)
  nat n i hi := T.square (f.nat n i hi)

def onMap (f : GS.Map A B) : Sim.Map (T.apply A) (T.apply B) where
  toHom := T.onHom f.toHom
  deg n i hi := T.square (f.deg n i hi)

end GFun

/-- Linear maps regarded as group maps. -/
def mulMap {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →ₗ[ℤ] N) :
    Multiplicative M →* Multiplicative N := f.toAddMonoidHom.toMultiplicative

abbrev Sim.mul (A : Sim) : GS where
  G n := Multiplicative (A.X n)
  d n i := mulMap (A.d n i)
  s n i := mulMap (A.s n i)
  dd n i j hi hj x := congrArg Multiplicative.ofAdd (A.dd n i j hi hj x.toAdd)
  id0 n i hi x := congrArg Multiplicative.ofAdd (A.id0 n i hi x.toAdd)
  id1 n i hi x := congrArg Multiplicative.ofAdd (A.id1 n i hi x.toAdd)
  lt n i j hi hj x := congrArg Multiplicative.ofAdd (A.lt n i j hi hj x.toAdd)
  gt n i j hj hi x := congrArg Multiplicative.ofAdd (A.gt n i j hj hi x.toAdd)

variable {A B : Sim}

def Sim.Hom.mul (f : Sim.Hom A B) : GS.Hom A.mul B.mul where
  app n := mulMap (M := A.X n) (N := B.X n) (f.app n)
  nat n i hi x := congrArg Multiplicative.ofAdd (f.nat n i hi x.toAdd)

def Sim.Map.mul (f : Sim.Map A B) : GS.Map A.mul B.mul where
  toHom := f.toHom.mul
  deg n i hi x := congrArg Multiplicative.ofAdd (f.deg n i hi x.toAdd)

def GFun.onHty (T : GFun) (H : Sim.Hty A B) :
    Sim.Hty (T.apply A.mul) (T.apply B.mul) where
  h n i := T.map (mulMap (M := A.X n) (N := B.X (n+1)) (H.h n i))
  mid n i hi := T.square (fun x => congrArg Multiplicative.ofAdd (H.mid n i hi x.toAdd))
  lt n i j hi hj := T.square (fun x => congrArg Multiplicative.ofAdd (H.lt n i j hi hj x.toAdd))
  gt n i j hj hi := T.square (fun x => congrArg Multiplicative.ofAdd (H.gt n i j hj hi x.toAdd))

/-- The unfiltered group ring. -/
def ringF : GFun where
  F G _ := ZR G
  map f := (rmap f).toLinearMap
  id := rmap_id_apply
  comp := rmap_comp_apply

/-- The power of the augmentation ideal, with power zero the whole
integral group ring. -/
def powerF (m : ℕ) : GFun where
  F G _ := fil G m
  map f := linFil f m
  id x := Subtype.ext (rmap_id_apply x.val)
  comp f g x := Subtype.ext (rmap_comp_apply f g x.val)

/-- The homogeneous quotient of successive powers. -/
def gradedF (m : ℕ) : GFun where
  F G _ := T G m
  map f := tMap f m
  id x := by
    obtain ⟨x, rfl⟩ := proj_surj _ _ x
    rw [tMap_proj]
    exact congrArg (proj _ _) (Subtype.ext (rmap_id_apply x.val))
  comp f g x := by
    obtain ⟨x, rfl⟩ := proj_surj _ _ x
    rw [tMap_proj, tMap_proj, tMap_proj]
    exact congrArg (proj _ _) (Subtype.ext (rmap_comp_apply f g x.val))

namespace GS

variable (S : GS)

abbrev algebra : Sim := ringF.apply S
abbrev powers (m : ℕ) : Sim := (powerF m).apply S
abbrev graded (m : ℕ) : Sim := (gradedF m).apply S

lemma algebra_free : S.algebra.IsFree := fun n => freeRing (S.G n)

lemma powers_free (m : ℕ) : (S.powers m).IsFree := by
  intro n
  have := freeRing (S.G n)
  exact free_of_injective (fil (S.G n) m).subtype (Submodule.subtype_injective _)

def powerInc (m : ℕ) : Sim.Hom (S.powers m) S.algebra where
  app n := (fil (S.G n) m).subtype
  nat _ _ _ _ := rfl

def successive (m : ℕ) : Sim.Hom (S.powers (m+1)) (S.powers m) where
  app _ := Submodule.inclusion (fil_anti (Nat.le_succ m))
  nat _ _ _ _ := rfl

def quotient (m : ℕ) : Sim.Hom (S.powers m) (S.graded m) where
  app n := proj (fil (S.G n) m) (fil (S.G n) (m+1))
  nat _ _ _ _ := rfl

lemma graded_short (m : ℕ) : Sim.Short (S.successive m) (S.quotient m) where
  inj _ := Submodule.inclusion_injective (fil_anti (Nat.le_succ m))
  surj _ := proj_surj _ _
  ker n x := by
    change proj _ _ x = 0 ↔ _
    erw [proj_zero]
    exact ⟨fun h => ⟨⟨x.val, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

/-- (A1) for the graded pieces follows from (A1) for the powers. -/
lemma graded_vanish (h : ∀ a, (S.powers a).Vanish a) (a : ℕ) :
    (S.graded a).Vanish a := by
  intro n hn
  exact (S.graded_short a).right (h a n hn) (fun j hj => h _ _ (by omega))

end GS
end
end XG.Chain
