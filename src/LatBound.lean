import LatBoundReduce

/-! Explicit generators for the integral solutions of a bounded system.
The executable enumeration only filters a box. It does not choose a minor. -/
namespace XG.Lat
variable {N d : ℕ} {I : Type}

theorem generated_rectangular [Fintype I] (A : Fin N → I → ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d)
    (x : Fin N → ℤ) (hx : ∀ i, ∑ j, x j * A j i = 0) :
    x ∈ AddSubgroup.closure {z : Fin N → ℤ |
      (∀ i, ∑ j, z j * A j i = 0) ∧ ∀ j, (z j).natAbs ≤ radius N d} := by
  let S := {z : Fin N → ℤ |
    (∀ i, ∑ j, z j * A j i = 0) ∧ ∀ j, (z j).natAbs ≤ radius N d}
  obtain ⟨g,D,_,hg,h⟩ := decompose A ha
  obtain ⟨y,hy,hb,he⟩ := h x hx
  have hmem (j : Fin N) : g j ∈ AddSubgroup.closure S :=
    AddSubgroup.subset_closure ⟨(hg j).1,fun i =>
      ((hg j).2 i).trans (Nat.le_mul_of_pos_left _ j.pos)⟩
  rw [he]
  exact (AddSubgroup.closure S).add_mem (AddSubgroup.subset_closure ⟨hy,hb⟩)
    ((AddSubgroup.closure S).sum_mem fun j _ =>
      (AddSubgroup.closure S).zsmul_mem (hmem j) (x j / D))

theorem generated {N d : ℕ} (A : Fin N → Fin N → ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d) (x : Fin N → ℤ)
    (hx : ∀ i, ∑ j, x j * A j i = 0) :
    x ∈ AddSubgroup.closure {z : Fin N → ℤ |
      (∀ i, ∑ j, z j * A j i = 0) ∧ ∀ j, (z j).natAbs ≤ radius N d} :=
  generated_rectangular A ha x hx

/-- All signed integers of absolute value at most R, in a finite set. -/
def interval (R : ℕ) : Finset ℤ :=
  (Finset.range (2*R + 1)).image fun t : ℕ => (t : ℤ) - R

theorem mem_interval (R : ℕ) (z : ℤ) : z ∈ interval R ↔ z.natAbs ≤ R := by
  rw [interval, Finset.mem_image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [Finset.mem_range] at ht
    omega
  · intro h
    refine ⟨(z + R).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega

theorem card_interval (R : ℕ) : (interval R).card = 2*R+1 := by
  rw [interval,Finset.card_image_of_injective,Finset.card_range]
  intro a b h
  change (a : ℤ) - R = (b : ℤ) - R at h
  omega

def box (N R : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset (fun _ : Fin N => interval R)

theorem mem_box (R : ℕ) (z : Fin N → ℤ) :
    z ∈ box N R ↔ ∀ j, (z j).natAbs ≤ R := by
  simp only [box,Fintype.mem_piFinset,mem_interval]

theorem card_box (N R : ℕ) : (box N R).card = (2*R+1)^N := by
  simp [box,Fintype.card_piFinset,card_interval]

variable [Fintype I] (A : Fin N → I → ℤ)

/-- A finite family of generators computed entirely by arithmetic and
finite enumeration. The bound hypothesis is needed only for completeness. -/
def generators (d : ℕ) : Finset (Fin N → ℤ) :=
  (box N (radius N d)).filter fun z => ∀ i, ∑ j, z j * A j i = 0

theorem mem_generators (d : ℕ) (z : Fin N → ℤ) :
    z ∈ generators A d ↔
      (∀ i, ∑ j, z j * A j i = 0) ∧ ∀ j, (z j).natAbs ≤ radius N d := by
  rw [generators,Finset.mem_filter,mem_box,and_comm]

theorem card_generators_le (d : ℕ) :
    (generators A d).card ≤ (2 * radius N d + 1)^N :=
  (Finset.card_filter_le _ _).trans_eq (card_box N (radius N d))

theorem mem_closure_generators_iff (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d)
    (x : Fin N → ℤ) :
    x ∈ AddSubgroup.closure (↑(generators A d) : Set (Fin N → ℤ)) ↔
      ∀ i, ∑ j, x j * A j i = 0 := by
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact ((mem_generators A d y).mp hy).1
    | zero => simp
    | add y z _ _ hy hz =>
      intro i
      simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,hy i,hz i,add_zero]
    | neg y _ hy =>
      intro i
      simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,hy i,neg_zero]
  · intro hx
    have hs : (↑(generators A d) : Set (Fin N → ℤ)) =
        {z : Fin N → ℤ | (∀ i, ∑ j, z j * A j i = 0) ∧
          ∀ j, (z j).natAbs ≤ radius N d} :=
      Set.ext (mem_generators A d)
    rw [hs]
    exact generated_rectangular A ha x hx

/-- The box coordinates fit in the magnitude bits already used for the
modular bound. This does not make the enumeration polynomial time. -/
theorem radius_bits (N d : ℕ) : radius N d < 2 ^ ((N+2)^2 * (d+1)) := by
  calc
    _ ≤ 2 ^ (N + (N*N + d*N)) := by
      rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self.le
        (XG.RatPoly.Modular.factorial_bound N d)
    _ < _ := Nat.pow_lt_pow_right (by decide) (by nlinarith [Nat.zero_le (N^2*d)])

/-- Push the computed finite family through any additive map, for example
the map from coefficients of columns to their exponent vectors. -/
theorem image_generated_iff {G : Type*} [AddGroup G] [DecidableEq G]
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d) (f : (Fin N → ℤ) →+ G) (y : G) :
    y ∈ AddSubgroup.closure (↑((generators A d).image f) : Set G) ↔
      ∃ x : Fin N → ℤ, (∀ i, ∑ j, x j * A j i = 0) ∧ f x = y := by
  rw [Finset.coe_image,← f.map_closure,AddSubgroup.mem_map]
  simp_rw [mem_closure_generators_iff A ha]

/-- A homomorphism vanishes on the integral kernel exactly when it
vanishes on the explicitly enumerated family. -/
theorem vanishes_iff {G : Type*} [AddGroup G]
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d) (f : (Fin N → ℤ) →+ G) :
    (∀ x : Fin N → ℤ, (∀ i, ∑ j, x j * A j i = 0) → f x = 0) ↔
      ∀ x ∈ generators A d, f x = 0 := by
  constructor
  · intro h x hx
    exact h x ((mem_generators A d x).mp hx).1
  · intro h x hx
    have hker : AddSubgroup.closure (↑(generators A d) : Set (Fin N → ℤ)) ≤ f.ker :=
      (AddSubgroup.closure_le _).mpr fun y hy => AddMonoidHom.mem_ker.mpr (h y hy)
    exact AddMonoidHom.mem_ker.mp (hker ((mem_closure_generators_iff A ha x).mpr hx))

/-- Least exponent d with |A i j| ≤ 2^d everywhere. An empty set of
entries, or entries only in {-1,0,1}, gives exponent zero. -/
def entryExponent : ℕ :=
  let m := Finset.univ.sup fun i => Finset.univ.sup fun j => (A i j).natAbs
  if m ≤ 1 then 0 else (m-1).log2 + 1

theorem entryExponent_le_iff (d : ℕ) :
    entryExponent A ≤ d ↔ ∀ i j, (A i j).natAbs ≤ 2^d := by
  let m := Finset.univ.sup fun i => Finset.univ.sup fun j => (A i j).natAbs
  have hm : m ≤ 2^d ↔ ∀ i j, (A i j).natAbs ≤ 2^d := by
    simp [m,Finset.sup_le_iff]
  rw [← hm]
  change (if m ≤ 1 then 0 else (m-1).log2 + 1) ≤ d ↔ _
  split
  · have : 0 < 2^d := by positivity
    omega
  · rw [Nat.succ_le_iff,Nat.log2_lt (by omega)]
    omega

/-- Standalone enumeration, taking just the integer matrix as input. -/
def kernelGenerators : Finset (Fin N → ℤ) := generators A (entryExponent A)

theorem kernelGenerators_spec (x : Fin N → ℤ) :
    x ∈ AddSubgroup.closure (↑(kernelGenerators A) : Set (Fin N → ℤ)) ↔
      ∀ i, ∑ j, x j * A j i = 0 :=
  mem_closure_generators_iff A ((entryExponent_le_iff A _).mp le_rfl) x

theorem kernelGenerators_image {G : Type*} [AddGroup G] [DecidableEq G]
    (f : (Fin N → ℤ) →+ G) (y : G) :
    y ∈ AddSubgroup.closure (↑((kernelGenerators A).image f) : Set G) ↔
      ∃ x : Fin N → ℤ, (∀ i, ∑ j, x j * A j i = 0) ∧ f x = y :=
  image_generated_iff A ((entryExponent_le_iff A _).mp le_rfl) f y

#print axioms entryExponent_le_iff
#print axioms kernelGenerators_spec
#print axioms kernelGenerators_image
#print axioms radius_bits
#print axioms image_generated_iff
#print axioms vanishes_iff
#print axioms generated
#print axioms generated_rectangular
#print axioms mem_generators
#print axioms card_generators_le
#print axioms mem_closure_generators_iff

end XG.Lat
