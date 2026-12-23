import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Finset.Basic

/- A contravariant group on one set W = X × Bool.
   Values on subboxes are represented by lifts to W. A nonempty subbox
   admits a retraction, so this representation is lossless. -/
namespace Boxes
variable {X G ι : Type*} [Group G] [DecidableEq X]
abbrev W (X : Type*) := X × Bool
abbrev E (X : Type*) := W X → W X
structure Pull (X G : Type*) [Group G] where
  act : E X → G →* G
  comp : ∀ (u v : E X) (x : G), act u (act v x) = act (v ∘ u) x

def onBox (T : Finset X) (u : E X) : Prop := ∀ w, (u w).1 ∈ T
def bottom (u : E X) : Prop := ∀ w, (u w).2 = false

def collapse (S : Finset X) (w : W X) : W X :=
  (w.1, if w.1 ∈ S then w.2 else false)

def pivot (T S : Finset X) (j : X) (w : W X) : W X :=
  if w.1 ∈ T then collapse S w else (j, false)

lemma onTarget {T : Finset X} (S : Finset X) (j : X) {u : E X}
    (hu : onBox T u) : pivot T S j ∘ u = collapse S ∘ u := by
  funext w
  simp [pivot, hu w]

lemma inBoth {T B : Finset X} (S : Finset X) {j : X} {u : E X}
    (hj : j ∈ T) (hb : j ∈ B) (hu : onBox B u) :
    onBox T (pivot T S j ∘ u) ∧ onBox B (pivot T S j ∘ u) := by
  constructor <;> intro w <;> simp only [Function.comp_apply, pivot]
  · split <;> simp_all [collapse]
  · split
    · exact hu w
    · exact hb

lemma sameOff {T S : Finset X} {j : X} {u : E X}
    (hu : ∀ w, (u w).1 ≠ j) :
    pivot T (insert j S) j ∘ u = pivot T S j ∘ u := by
  funext w
  simp [pivot, collapse, hu w]

lemma sameBot {T S : Finset X} {j : X} {u : E X}
    (hu : bottom u) :
    pivot T (insert j S) j ∘ u = pivot T S j ∘ u := by
  funext w
  simp [pivot, collapse, hu w]

variable (L : Pull X G)

/-- Extend r from T, preserving 1 on every earlier box and on the bottom. -/
theorem patch (T : Finset X) (A : Finset ι) (V : ι → Finset X) (r : G)
    (base : ∀ u, onBox T u → bottom u → L.act u r = 1)
    (old : ∀ i ∈ A, ∀ u, onBox T u → onBox (V i) u → L.act u r = 1) :
    ∃ z : G, (∀ u, onBox T u → L.act u z = L.act u r) ∧
      (∀ u, bottom u → L.act u z = 1) ∧
      (∀ i ∈ A, ∀ u, onBox (V i) u → L.act u z = 1) := by
  have aux (S : Finset X) (hs : S ⊆ T) :
      ∃ z : G, (∀ u, onBox T u → L.act u z = L.act (collapse S ∘ u) r) ∧
        (∀ u, bottom u → L.act u z = 1) ∧
        (∀ i ∈ A, ∀ u, onBox (V i) u → L.act u z = 1) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1, ?_, fun u _ => map_one _, fun _ _ _ _ => map_one _⟩
      intro u hu
      rw [map_one, base (collapse ∅ ∘ u) (fun w => hu w) (by intro w; simp [collapse])]
    | @insert j S _ ih =>
      obtain ⟨hj, hs⟩ := Finset.insert_subset_iff.mp hs
      obtain ⟨z, hz, hz0, hA⟩ := ih hs
      refine ⟨L.act (pivot T (insert j S) j) r * (L.act (pivot T S j) r)⁻¹ * z,
        ?_, ?_, ?_⟩
      · intro u hu
        rw [map_mul, map_mul, map_inv, L.comp, L.comp,
            onTarget _ _ hu, onTarget _ _ hu, hz _ hu, inv_mul_cancel_right]
      · intro u hu
        rw [map_mul, map_mul, map_inv, L.comp, L.comp, sameBot hu,
            mul_inv_cancel, one_mul, hz0 _ hu]
      · intro i hi u hu
        rw [map_mul, map_mul, map_inv, L.comp, L.comp, hA i hi _ hu, mul_one]
        by_cases hb : j ∈ V i
        · have e (U : Finset X) : L.act (pivot T U j ∘ u) r = 1 :=
            (inBoth U hj hb hu).elim (old i hi _)
          rw [e, e, mul_inv_cancel]
        · have away : ∀ w, (u w).1 ≠ j := fun w h => hb (h ▸ hu w)
          rw [sameOff away, mul_inv_cancel]
  obtain ⟨z, hz, h0, hA⟩ := aux T (fun _ h => h)
  refine ⟨z, ?_, h0, hA⟩
  intro u hu
  have e : collapse T ∘ u = u := by
    funext w
    simp [collapse, hu w]
  rw [hz _ hu, e]

/-- Simultaneous extension from an arbitrary finite collection of boxes. -/
theorem extend (A : Finset ι) (V : ι → Finset X) (b : G) (v : ι → G)
    (base : ∀ i ∈ A, ∀ u, onBox (V i) u → bottom u → L.act u (v i) = L.act u b)
    (comp : ∀ i ∈ A, ∀ j ∈ A, ∀ u, onBox (V i) u → onBox (V j) u →
      L.act u (v i) = L.act u (v j)) :
    ∃ z : G, (∀ u, bottom u → L.act u z = L.act u b) ∧
      (∀ i ∈ A, ∀ u, onBox (V i) u → L.act u z = L.act u (v i)) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨b, fun _ _ => rfl, by simp⟩
  | @insert j A _ ih =>
    have sub := Finset.subset_insert j A
    have jj := Finset.mem_insert_self j A
    obtain ⟨z, h0, hz⟩ := ih (fun i hi => base i (sub hi))
      (fun i hi k hk => comp i (sub hi) k (sub hk))
    have r0 : ∀ u, onBox (V j) u → bottom u → L.act u (v j * z⁻¹) = 1 := by
      intro u hu hb
      rw [map_mul, map_inv, base j jj u hu hb, h0 u hb, mul_inv_cancel]
    have rA : ∀ i ∈ A, ∀ u, onBox (V j) u → onBox (V i) u →
        L.act u (v j * z⁻¹) = 1 := by
      intro i hi u hj hi'
      rw [map_mul, map_inv, hz i hi u hi', comp j jj i (sub hi) u hj hi', mul_inv_cancel]
    obtain ⟨y, hy, y0, yA⟩ := patch L (V j) A V (v j * z⁻¹) r0 rA
    refine ⟨y * z, ?_, ?_⟩
    · intro u hu
      rw [map_mul, y0 u hu, one_mul, h0 u hu]
    · intro i hi u hu
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [map_mul, hy u hu, map_mul, map_inv, inv_mul_cancel_right]
      · rw [map_mul, yA i hi u hu, one_mul, hz i hi u hu]

#print axioms Boxes.patch
#print axioms Boxes.extend
end Boxes

