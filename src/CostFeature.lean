import CostPattern
import DifferenceTest
import Primitive

/-! Extend subword counts to integral polynomials on the free group.
We use positive lists in reverse multiplication order throughout, so
that removing the head of the list removes the rightmost factor. -/
namespace XG.RatPoly
noncomputable section
open RightDiff Aug
variable {X Y : Type} {k m n : ℕ}

def rpos (l : List X) : FreeGroup X := pos l.reverse

@[simp] theorem rpos_nil : rpos ([] : List X) = 1 := by simp [rpos,pos]

@[simp] theorem rpos_cons (a : X) (l : List X) :
    rpos (a::l) = rpos l * FreeGroup.of a := by
  simp [rpos,pos]

@[simp] theorem map_rpos (q : X → Y) (l : List X) :
    FreeGroup.map q (rpos l) = rpos (l.map q) := by
  induction l with
  | nil => simp
  | cons a l ih => rw [rpos_cons, map_mul, ih, List.map_cons, rpos_cons]; rfl

theorem score_rpos (t : Targets m) (l : List (Fin m)) :
    (score t (rpos l)).toAdd = (l.map t).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [rpos_cons, map_mul, toAdd_mul, ih, add_comm, List.map_cons, List.sum_cons]
    simp [score]

section
variable [DecidableEq X]

def subcount : List X → FreeGroup X → ℤ
  | [] => fun _ => 1
  | a::u => Prim.integrate (fun b g => if b = a then subcount u g else 0)

theorem subcount_one (u : List X) :
    subcount u 1 = (([([] : List X)].count u) : ℤ) := by
  cases u <;> simp [subcount]

theorem subcount_rpos (u l : List X) :
    subcount u (rpos l) = (l.sublists'.count u : ℤ) := by
  induction l generalizing u with
  | nil => simpa using subcount_one u
  | cons b l ih =>
    rw [rpos_cons, List.sublists'_cons, List.count_append, Nat.cast_add, ← ih]
    cases u with
    | nil =>
      have h : (l.sublists'.map (List.cons b)).count [] = 0 :=
        List.count_eq_zero.mpr (by simp)
      rw [h]; simp [subcount]
    | cons a u =>
      rw [subcount, Prim.integrate_letter]
      by_cases e : b = a
      · subst b
        rw [ite_eq_left rfl, ih, List.count_map_of_injective _ _ (by
          intro i j h; exact (List.cons.inj h).2)]
      · have h : (l.sublists'.map (List.cons b)).count (a::u) = 0 :=
          List.count_eq_zero.mpr (by simp [e])
        rw [h, ite_eq_right e, Nat.cast_zero]

theorem subcount_van (u : List X) : Van (u.length+1) (subcount u) := by
  induction u with
  | nil =>
    apply Jet.test_van
    apply Jet.on_free
    intro b
    apply Jet.good_of_van
    rw [show D (FreeGroup.of b) (subcount []) = (0 : FreeGroup X → ℤ)
      by funext g; simp [D,subcount]]
    exact vanZero _
  | cons a u ih =>
    apply Jet.test_van
    apply Jet.on_free
    intro b
    apply Jet.good_of_van
    have e : D (FreeGroup.of b) (subcount (a::u)) =
        if b = a then subcount u else 0 := by
      funext g
      by_cases h : b = a <;> simp [D,subcount,Prim.integrate_letter,h]
    rw [e]
    split
    · exact ih
    · exact vanZero _

end

theorem van_of_le {G R : Type} [Group G] [Ring R] {f : G → R} {d e : ℕ}
    (h : Van d f) (de : d ≤ e) : Van e f :=
  (van_iff _ _).mpr fun _ hz => (van_iff _ _).mp h _ (fil_anti de hz)

theorem van_product {G R I : Type} [Group G] [CommRing R] (s : ℕ)
    (f : I → G → R) (hf : ∀ i, Van (s+1) (f i)) (l : Finset I) :
    Van (l.card*s+1) (fun g => ∏ i ∈ l, f i g) := by
  classical
  induction l using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, zero_mul, Finset.prod_empty]
    rw [Van]
    intro x
    rw [show D x (fun _ : G => (1:R)) = 0 by funext g; simp [D]]
    exact vanZero _
  | @insert a l ha ih =>
    simp only [Finset.card_insert_of_notMem ha,Finset.prod_insert ha,add_mul,one_mul]
    rw [Nat.add_comm (l.card*s) s]
    exact product _ _ (hf a) ih

def featurePoly (q : Table k m n) {s : ℕ} (u : Fin k → Pattern n s)
    (g : FreeGroup (Fin m)) : ℤ :=
  ∏ i, subcount (u i).val (FreeGroup.map (q i) g)

theorem featurePoly_pos (q : Table k m n) {s : ℕ} (u : Fin k → Pattern n s)
    (l : List (Fin m)) : featurePoly q u (rpos l) = feature q s u l := by
  simp [featurePoly,feature,subcount_rpos]

theorem featurePoly_van (q : Table k m n) {s : ℕ} (u : Fin k → Pattern n s) :
    Van (k*s+1) (featurePoly q u) := by
  have H := van_product s (fun i => (subcount (u i).val) ∘ (FreeGroup.map (q i)))
    (fun i => Jet.van_comp _ (van_of_le (subcount_van _) (Nat.succ_le_succ (u i).property)))
    Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at H
  exact H

theorem score_van (t : Targets m) : Van 2 (fun w => (score t w).toAdd) := by
  rw [Van]
  intro x
  rw [Van]
  intro y
  rw [Van]
  funext g
  simp [D,add_sub_cancel_left]

end
end XG.RatPoly
