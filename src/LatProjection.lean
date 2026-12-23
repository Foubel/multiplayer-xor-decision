import CycGram
import LatDual

/-! The exact *integral* relation lattice is a projection of a single
integer kernel. It is important to test every finite character, including
characters at prime-power moduli. -/
namespace XG.Lat
open RatPoly

variable {k m n r : ℕ}

def relations (q : Table k m n) : AddSubgroup (Fin m → ℤ) where
  carrier := lattice (exactWord q)
  zero_mem' := ⟨1,fun i => map_one _,by simp⟩
  add_mem' := by
    rintro _ _ ⟨w, hw, rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨w*v,fun i => by rw [map_mul,hw i,hv i,one_mul],by rw [map_mul,toAdd_mul]⟩
  neg_mem' := by
    rintro _ ⟨w, hw,rfl⟩
    exact ⟨w⁻¹,fun i => by rw [map_inv,hw i,inv_one],by rw [map_inv,toAdd_inv]⟩

def ker (q : Table k m n) (s : ℕ) : AddSubgroup (Ind k m s → ℤ) where
  carrier := {x | ∀ i, ∑ j, x j * gram q s j i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hx i,hy i,add_zero]
  neg_mem' := by
    intro x hx i
    simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,hx i,neg_zero]

def emit (k m s : ℕ) : (Ind k m s → ℤ) →+ (Fin m → ℤ) where
  toFun x e := ∑ j, x j * (((cols k m s).get j).count e : ℤ)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]

def projected (q : Table k m n) (s : ℕ) : AddSubgroup (Fin m → ℤ) :=
  (ker q s).map (emit k m s)

theorem by_count (t : Fin m → ZMod r) (l : List (Fin m)) :
    ∑ i, (l.count i : ZMod r) * t i = (l.map t).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih]
    simp [ite_mul,apply_ite,add_comm]

theorem pairing (s : ℕ) (t : Fin m → ZMod r) (x : Ind k m s → ℤ) :
    ∑ i, emit k m s x i • t i = ∑ j, (x j : ZMod r) * Cyclic.labels k s t j := by
  change ∑ i, (∑ j, x j * (((cols k m s).get j).count i : ℤ)) • t i = _
  simp only [zsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum,by_count]; rfl

theorem on_relations (q : Table k m n) (t : Fin m → ZMod r) :
    (∀ y ∈ relations q, ∑ i, y i • t i = 0) ↔ Cyclic.Valid q t := by
  constructor
  · intro h w hw
    have e := h _ ⟨w,hw,rfl⟩
    rw [← Cyclic.score_counts] at e
    exact congrArg Multiplicative.ofAdd e
  · rintro h _ ⟨w,hw,rfl⟩
    rw [← Cyclic.score_counts,h w hw]
    rfl

theorem on_projected (q : Table k m n) (s : ℕ) (t : Fin m → ZMod r) :
    (∀ y ∈ projected q s, ∑ i, y i • t i = 0) ↔ Cyclic.Test q t s := by
  constructor
  · intro h x hx
    rw [← pairing]
    exact h _ ⟨x,hx,rfl⟩
  · rintro h _ ⟨x,hx,rfl⟩
    rw [pairing,h x hx]

theorem same (A B : AddSubgroup (Fin m → ℤ))
    (h : ∀ (r : ℕ), 2 ≤ r → ∀ t : Fin m → ZMod r,
      (∀ y ∈ A, ∑ i, y i • t i = 0) ↔ (∀ y ∈ B, ∑ i, y i • t i = 0)) : A = B := by
  apply le_antisymm
  · intro x hx
    by_contra hb
    obtain ⟨r, hr,t,ht,hx'⟩ := separate B x hb
    exact hx' ((h r hr t).mpr ht x hx)
  · intro x hx
    by_contra ha
    obtain ⟨r, hr,t,ht,hx'⟩ := separate A x ha
    exact hx' ((h r hr t).mp ht x hx)

theorem projection_eq (q : Table k m n) : projected q (degree k) = relations q := by
  refine same _ _ fun r _ t => ?_
  rw [on_projected,on_relations,Cyclic.valid_test]

#print axioms projection_eq
end XG.Lat
