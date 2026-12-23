import BWHCancelBasic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! The game group of Bene Watts and Helton, Section 2.1.3, as a group
presentation. A tag of none is the central involution; some (i,x) is
question x for player i. Only distinct tags commute by decree, where
the tag of a player-question pair is just the player. -/

namespace XG.BWH

abbrev Letter (k n : ℕ) := Option (Fin k × Fin n)
variable {k m n : ℕ}

def tag (a : Letter k n) : Option (Fin k) := a.map Prod.fst

inductive Rel (k n : ℕ) : FreeGroup (Letter k n) → Prop
  | square (a) : Rel k n (FreeGroup.of a * FreeGroup.of a)
  | cross (a b) (h : tag a ≠ tag b) : Rel k n
      (FreeGroup.of a * FreeGroup.of b * (FreeGroup.of b * FreeGroup.of a)⁻¹)

def rels (k n : ℕ) : Set (FreeGroup (Letter k n)) := {r | Rel k n r}

abbrev G (k n : ℕ) := PresentedGroup (rels k n)
def gen (a : Letter k n) : G k n := PresentedGroup.of a
def sigma (k n : ℕ) : G k n := gen none
def x (i : Fin k) (v : Fin n) : G k n := gen (some (i,v))

theorem square (a : Letter k n) : gen a * gen a = 1 := by
  have h := PresentedGroup.one_of_mem (rels := rels k n) (x := _) (Rel.square a)
  rw [map_mul] at h
  exact h

theorem independent (a b : Letter k n) (h : tag a ≠ tag b) : Commute (gen a) (gen b) := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels k n)
    (x := FreeGroup.of a * FreeGroup.of b) (y := FreeGroup.of b * FreeGroup.of a)
    (Rel.cross a b h)
  rw [map_mul, map_mul] at e
  exact e

theorem disjoint (i j : Fin k) (h : i ≠ j) (v w : Fin n) : Commute (x i v) (x j w) :=
  independent _ _ (fun e => h (Option.some.inj e))

theorem central (i : Fin k) (v : Fin n) : Commute (x i v) (sigma k n) :=
  independent _ _ (by simp [tag])

section Map
variable {A : Type} [Group A]

def lift (f : Letter k n → A) (sq : ∀ a, f a * f a = 1)
    (comm : ∀ a b, tag a ≠ tag b → Commute (f a) (f b)) : G k n →* A :=
  PresentedGroup.toGroup (f := f) (by
    intro r hr
    change Rel k n r at hr
    cases hr with
    | square a => simp only [map_mul, FreeGroup.lift_apply_of, sq]
    | cross a b h =>
      simp only [map_mul,map_inv,FreeGroup.lift_apply_of,(comm a b h).eq,mul_inv_cancel])

theorem lift_gen (f : Letter k n → A) (sq : ∀ a, f a * f a = 1)
    (comm : ∀ a b, tag a ≠ tag b → Commute (f a) (f b)) (a : Letter k n) :
    lift f sq comm (gen a) = f a := PresentedGroup.toGroup.of _

/-- Send one player's questions to arbitrary involutions and everything
else, including the central element, to the identity. -/
def test (i : Fin k) (f : Fin n → A) : Letter k n → A
  | none => 1
  | some (j,v) => if i = j then f v else 1

def probe (i : Fin k) (f : Fin n → A) (hf : ∀ v, f v * f v = 1) : G k n →* A :=
  lift (test i f) (by
    rintro (_|⟨j,v⟩)
    · exact one_mul _
    · simp only [test]; split <;> simp [hf]) (by
    rintro (_|⟨j,v⟩) (_|⟨p,w⟩) h
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · simp only [test]
      by_cases hj : i = j
      · have hp : i ≠ p := fun hp => h (by rw [← hj,← hp]; rfl)
        simp only [ite_eq_right hp]
        exact Commute.one_right _
      · rw [ite_eq_right hj]
        exact Commute.one_left _)

theorem probe_x (i j : Fin k) (f : Fin n → A) (hf : ∀ v, f v * f v = 1) (v : Fin n) :
    probe i f hf (x j v) = if i = j then f v else 1 := by
  rw [probe,x,lift_gen]; rfl

theorem probe_sigma (i : Fin k) (f : Fin n → A) (hf : ∀ v, f v * f v = 1) :
    probe i f hf (sigma k n) = 1 := by
  rw [probe,sigma,lift_gen]; rfl

end Map

def signLetter (a : Letter k n) : Multiplicative (ZMod 2) :=
  if a = none then Multiplicative.ofAdd 1 else 1

def parity (k n : ℕ) : G k n →* Multiplicative (ZMod 2) :=
  lift signLetter (fun a => by
    have e : ∀ z : ZMod 2, z + z = 0 := by decide
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul,e,toAdd_one]) (fun _ _ _ => Commute.all _ _)

theorem sigma_ne_one (k n : ℕ) : sigma k n ≠ 1 := by
  intro h
  have e := congrArg (parity k n) h
  rw [parity,sigma,lift_gen,map_one,signLetter,ite_eq_left rfl] at e
  exact one_ne_zero (show (1 : ZMod 2) = 0 from congrArg Multiplicative.toAdd e)

#print axioms sigma_ne_one
end XG.BWH
