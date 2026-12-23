import LatProjection
import LatBound
import CycPoint

/-! A bounded enumeration of integral generators, with no saturation
step and no choice of basis at runtime. -/
namespace XG.Lat
open RatPoly
open Pointed (Away)
variable {k m n : ℕ}

def columns (q : Table k m n) (s : ℕ) : Finset (Fin m → ℤ) :=
  (generators (gram q s) (bits k s)).image (emit k m s)

def family (q : Table k m n) := columns q (degree k)

theorem span (q : Table k m n) (s : ℕ) :
    AddSubgroup.closure (↑(columns q s) : Set (Fin m → ℤ)) = projected q s := by
  have K : AddSubgroup.closure (↑(generators (gram q s) (bits k s)) :
      Set (Ind k m s → ℤ)) = ker q s := by
    apply SetLike.ext
    exact mem_closure_generators_iff (gram q s) (gram_le q s)
  rw [columns,Finset.coe_image,← AddMonoidHom.map_closure,K,projected]

theorem exact_family (q : Table k m n) :
    AddSubgroup.closure (↑(family q) : Set (Fin m → ℤ)) = relations q :=
  (span q (degree k)).trans (projection_eq q)

theorem words_iff (q : Table k m n) (x : Fin m → ℤ) :
    x ∈ AddSubgroup.closure (↑(family q) : Set (Fin m → ℤ)) ↔
      ∃ w, (∀ i, FreeGroup.map (q i) w = 1) ∧ (exponents _ w).toAdd = x := by
  rw [exact_family]
  rfl

theorem family_le (q : Table k m n) :
    (family q).card ≤ (2 * radius (cols k m (degree k)).length (bits k (degree k)) + 1)
      ^ (cols k m (degree k)).length :=
  Finset.card_image_le.trans (card_generators_le _ _)

def dropBase (o : Fin m) : (Fin m → ℤ) →+ (Away o → ℤ) where
  toFun x e := x e.val
  map_zero' := rfl
  map_add' _ _ := rfl

def pointedFamily (q : Table k m n) (o : Fin m) : Finset (Away o → ℤ) :=
  (family q).image (dropBase o)

theorem pointed_family (q : Table k m n) (o : Fin m) (hk : 0 < k) :
    (↑(AddSubgroup.closure (↑(pointedFamily q o) : Set (Away o → ℤ))) :
      Set (Away o → ℤ)) = Cyclic.obstruction q o := by
  rw [pointedFamily,Finset.coe_image,← AddMonoidHom.map_closure,exact_family]
  change dropBase o '' lattice (exactWord q) = _
  rw [Cyclic.obstruction_image q o hk,Set.image_image]
  have e : (fun z => dropBase o (Cyclic.Origin.extend o z)) = id := by
    funext z i
    exact Cyclic.Origin.extend_away _ _ _
  rw [e,Set.image_id]

theorem at_depth (q : Table k m n) (o : Fin m) (hk : 0 < k) :
    (↑(AddSubgroup.closure (↑(pointedFamily q o) : Set (Away o → ℤ))) :
      Set (Away o → ℤ)) = Cyclic.obstructionAt q o (degree k) :=
  (pointed_family q o hk).trans (Cyclic.obstruction_exact q o)

#print axioms exact_family
#print axioms pointed_family
#print axioms at_depth
end XG.Lat
