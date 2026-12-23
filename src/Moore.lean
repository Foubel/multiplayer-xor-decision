import Mathlib.Algebra.Group.Hom.Basic

/- A local fragment of a simplicial group in dimensions n+1, n, n-1 (n ≥ 1).
Indices outside the finite range are never used. The formulation needs only
the three families of identities occurring in the proof. -/
namespace Depth
variable {X Y Z X' Y' : Type*} [Group X] [Group Y] [Group Z] [Group X'] [Group Y']
variable {n : ℕ}

structure Faces (n : ℕ) (X Y Z : Type*) [Group X] [Group Y] [Group Z] where
  d : ℕ → X →* Y
  e : ℕ → Y →* Z
  s : ℕ → Y →* X
  lowerS : ℕ → Z →* Y
  dd : ∀ i j, i ≤ j → j ≤ n → ∀ u, e i (d (j+1) u) = e j (d i u)
  ds : ∀ i j, i < j → j ≤ n → ∀ u, d i (s j u) = lowerS (j-1) (e i u)
  dsEq : ∀ i, i ≤ n → ∀ u, d i (s i u) = u

namespace Faces
variable (F : Faces n X Y Z)

/-- Compatibility of all the specified faces. -/
def Compatible (a : ℕ → Y) : Prop :=
  ∀ i j, i ≤ j → j ≤ n → F.e i (a (j+1)) = F.e j (a i)

/-- The horn missing its last face always fills. -/
theorem fillHorn (a : ℕ → Y) (ha : F.Compatible a) (m : ℕ) (hm : m ≤ n+1) :
    ∃ u : X, ∀ i, i < m → F.d i u = a i := by
  induction m with
  | zero => exact ⟨1, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le_succ hm
    obtain ⟨u, hu⟩ := ih (Nat.le_succ_of_le hk)
    refine ⟨F.s k (a k * (F.d k u)⁻¹) * u, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | h
    · rw [map_mul, F.dsEq _ hk, inv_mul_cancel_right]
    · have hzero : F.e i (a k * (F.d k u)⁻¹) = 1 := by
        cases k with
        | zero => exact False.elim (Nat.not_lt_zero _ h)
        | succ j =>
          have hij := Nat.le_of_lt_succ h
          have hj := Nat.le_of_succ_le hk
          rw [map_mul, map_inv, ha i j hij hj, F.dd i j hij hj, hu i h,
            mul_inv_cancel]
      rw [map_mul, F.ds i k h hk, hzero, map_one, one_mul, hu i h]


variable (D : ℕ → X' →* Y') (f : X →* X') (g : Y →* Y')

/-- Moore cycles from the deeper level bound at the shallower level. -/
def Kills : Prop :=
  ∀ y : Y, (∀ i, i ≤ n → F.e i y = 1) →
    ∃ w : X', (∀ i, i ≤ n → D i w = 1) ∧ D (n+1) w = g y

/-- All compatible boundaries, with exactly the specified faces after mapping. -/
def Extends : Prop :=
  ∀ a : ℕ → Y, F.Compatible a → ∃ w : X', ∀ i, i ≤ n+1 → D i w = g (a i)

theorem kills_iff_extends
    (nat : ∀ i, i ≤ n+1 → ∀ u, D i (f u) = g (F.d i u)) :
    F.Kills D g ↔ F.Extends D g := by
  constructor
  · intro hk a ha
    obtain ⟨u, hu⟩ := F.fillHorn a ha (n+1) (Nat.le_refl _)
    have hz : ∀ i, i ≤ n → F.e i (a (n+1) * (F.d (n+1) u)⁻¹) = 1 := by
      intro i hi
      rw [map_mul, map_inv, ha i n hi (Nat.le_refl _), F.dd i n hi (Nat.le_refl _),
        hu i (Nat.lt_succ_of_le hi), mul_inv_cancel]
    obtain ⟨w, hw, last⟩ := hk _ hz
    refine ⟨w * f u, ?_⟩
    intro i hi
    rw [map_mul, nat i hi]
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · rw [last, map_mul, map_inv, inv_mul_cancel_right]
    · rw [hw i (Nat.le_of_lt_succ h), hu i h, one_mul]
  · intro he y hy
    let a : ℕ → Y := fun i => if i = n+1 then y else 1
    have hs : ∀ i, i ≤ n → a i = 1 := by
      intro i hi
      simp [a, Nat.ne_of_lt (Nat.lt_succ_of_le hi)]
    have ha : F.Compatible a := by
      intro i j hij hj
      rw [hs i (Nat.le_trans hij hj), map_one]
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · simpa [a] using hy i hij
      · rw [hs (j+1) h, map_one]
    obtain ⟨w, hw⟩ := he a ha
    refine ⟨w, ?_, ?_⟩
    · intro i hi
      rw [hw i (Nat.le_succ_of_le hi), hs i hi, map_one]
    · simpa [a] using hw (n+1) (Nat.le_refl _)

#print axioms Depth.Faces.fillHorn
#print axioms Depth.Faces.kills_iff_extends
end Faces
end Depth
