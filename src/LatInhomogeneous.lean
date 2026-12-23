import LatResult
import LatAffine

/-! Exact membership by one affine system. The left block enforces the
Gram equations and the right block prescribes the exponent vector. Only the
bounded lists indexing the Gram matrix enter the calculation. -/
namespace XG.Lat
open RatPoly
open Pointed (Away)

variable {k m n : ℕ}

/-- The first argument after the degree is the index of the unknown.
The last argument chooses either a Gram equation or an exponent equation. -/
def augmented (q : Table k m n) (s : ℕ) (j : Ind k m s) : Ind k m s ⊕ Fin m → ℤ
  | .inl i => gram q s j i
  | .inr e => ((cols k m s).get j).count e

def prescribed (k s : ℕ) (x : Fin m → ℤ) : Ind k m s ⊕ Fin m → ℤ
  | .inl _ => 0
  | .inr e => x e

theorem augmented_iff (q : Table k m n) (s : ℕ) (x : Fin m → ℤ) (y : Ind k m s → ℤ) :
    (∀ i, ∑ j, y j * augmented q s j i = prescribed k s x i) ↔
      y ∈ ker q s ∧ emit k m s y = x := by
  constructor
  · intro h
    exact ⟨fun i => h (.inl i), funext fun e => h (.inr e)⟩
  · rintro ⟨hy,hx⟩ (i | e)
    · exact hy i
    · exact congrFun hx e

/-- At a general degree this tests the projection of the integer kernel. -/
def memberAt (q : Table k m n) (s : ℕ) (x : Fin m → ℤ) : Bool :=
  affineSolvable (augmented q s) (prescribed k s x)

theorem memberAt_iff (q : Table k m n) (s : ℕ) (x : Fin m → ℤ) :
    memberAt q s x = true ↔ x ∈ projected q s := by
  rw [memberAt,affineSolvable_iff,projected,AddSubgroup.mem_map]
  exact exists_congr (augmented_iff q s x)

/-- Use the certified degree for the exact relation lattice. -/
def member (q : Table k m n) (x : Fin m → ℤ) : Bool :=
  memberAt q (degree k) x

theorem member_iff (q : Table k m n) (x : Fin m → ℤ) :
    member q x = true ↔ x ∈ lattice (exactWord q) := by
  rw [member,memberAt_iff,projection_eq]
  rfl

theorem member_words (q : Table k m n) (x : Fin m → ℤ) :
    member q x = true ↔
      ∃ w, (∀ i, FreeGroup.map (q i) w = 1) ∧ (exponents _ w).toAdd = x :=
  member_iff q x

theorem member_family (q : Table k m n) (x : Fin m → ℤ) :
    member q x = true ↔ x ∈ AddSubgroup.closure (↑(family q) : Set (Fin m → ℤ)) :=
  (member_words q x).trans (words_iff q x).symm

/-- All solutions in the bounded search box, as a finite set of coefficient
vectors. This can provide a certificate for the augmented equations. -/
def coefficients (q : Table k m n) (x : Fin m → ℤ) : Finset (Ind k m (degree k) → ℤ) :=
  let A := augmented q (degree k)
  let b := prescribed k (degree k) x
  boundedSolutions A b (affineExponent A b)

theorem member_coefficients (q : Table k m n) (x : Fin m → ℤ) :
    member q x = true ↔ (coefficients q x).Nonempty :=
  decide_eq_true_iff

theorem coefficients_sound (q : Table k m n) (x : Fin m → ℤ) {y : Ind k m (degree k) → ℤ}
    (hy : y ∈ coefficients q x) :
    y ∈ ker q (degree k) ∧ emit k m (degree k) y = x := by
  let A := augmented q (degree k)
  let b := prescribed k (degree k) x
  exact (augmented_iff q (degree k) x y).mp
    ((mem_boundedSolutions A b (affineExponent A b) y).mp hy).2

/-- Restore the missing coordinate by the negative sum of all the others. -/
def pointedMember (q : Table k m n) (o : Fin m) (x : Away o → ℤ) : Bool :=
  member q (Cyclic.Origin.extend o x)

theorem pointedMember_iff (q : Table k m n) (o : Fin m) (x : Away o → ℤ) (hk : 0 < k) :
    pointedMember q o x = true ↔ x ∈ Cyclic.obstruction q o := by
  rw [pointedMember,member_iff,Cyclic.obstruction_image q o hk]
  constructor
  · rintro ⟨z,hz,he⟩
    rwa [← Cyclic.Origin.extend_injective o he]
  · exact fun hx => ⟨x,hx,rfl⟩

theorem pointedMember_at (q : Table k m n) (o : Fin m) (x : Away o → ℤ) (hk : 0 < k) :
    pointedMember q o x = true ↔ x ∈ Cyclic.obstructionAt q o (degree k) := by
  rw [pointedMember_iff q o x hk,Cyclic.obstruction_exact]

theorem pointedMember_family (q : Table k m n) (o : Fin m) (x : Away o → ℤ) (hk : 0 < k) :
    pointedMember q o x = true ↔
      x ∈ AddSubgroup.closure (↑(pointedFamily q o) : Set (Away o → ℤ)) := by
  rw [pointedMember_iff q o x hk,← pointed_family q o hk]
  rfl

theorem pointedMember_rebase (q : Table k m n) (o p : Fin m) (x : Away o → ℤ) :
    pointedMember q p (Cyclic.Origin.rebase o p x) = pointedMember q o x := by
  rw [pointedMember,pointedMember,Cyclic.Origin.extend_rebase]

/-- Recover the unpointed test by testing total weight and then dropping
one coordinate. The weight test is needed before passing to the basepoint. -/
theorem member_normalized (q : Table k m n) (o : Fin m) (x : Fin m → ℤ) (hk : 0 < k) :
    member q x = (decide (∑ e, x e = 0) && pointedMember q o (dropBase o x)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_iff]
  have restore (h : ∑ e, x e = 0) : Cyclic.Origin.extend o (dropBase o x) = x :=
    Cyclic.Origin.extend_restrict o h
  constructor
  · intro hx
    have hz : ∑ e, x e = 0 := by
      rw [member_iff,Cyclic.obstruction_image q o hk] at hx
      obtain ⟨z,_,rfl⟩ := hx
      exact Cyclic.Origin.extend_zero o z
    exact ⟨hz,by rw [pointedMember,restore hz]; exact hx⟩
  · rintro ⟨hz,hx⟩
    rwa [pointedMember,restore hz] at hx

#print axioms augmented_iff
#print axioms memberAt_iff
#print axioms member_iff
#print axioms member_words
#print axioms member_family
#print axioms member_coefficients
#print axioms coefficients_sound
#print axioms pointedMember_iff
#print axioms pointedMember_at
#print axioms pointedMember_family
#print axioms pointedMember_rebase
#print axioms member_normalized
end XG.Lat
