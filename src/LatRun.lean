import LatRaceSpec
import LatRaceCode
import LatResult

/-! Any integer query vector can be supplied as a signed word. The
word is an encoding of the query, with no promise on its projections. -/
namespace XG.Lat.Query
variable {k m n : ℕ}

def repeats (i : Fin m) (t : ℤ) := List.replicate t.natAbs (i,decide (0 ≤ t))
def represent (x : Fin m → ℤ) := (List.finRange m).flatMap (fun i => repeats i (x i))

theorem append (u v : List (Fin m × Bool)) :
    vector (u ++ v) = vector u + vector v := by
  rw [vector,← FreeGroup.mul_mk,map_mul,toAdd_mul]
  rfl

theorem repeats_at (i j : Fin m) (t : ℤ) :
    vector (repeats i t) j = if j = i then t else 0 := by
  by_cases e : j = i <;> by_cases ht : 0 ≤ t <;>
    simp [repeats,vector,exponents,FreeGroup.lift_mk,toAdd_pow,e,ht]
  rw [abs_of_neg (by omega : t < 0)]
  omega

theorem flatMap_at (x : Fin m → ℤ) (j : Fin m) (l : List (Fin m)) (h : l.Nodup) :
    vector (l.flatMap (fun i => repeats i (x i))) j = if j ∈ l then x j else 0 := by
  induction l with
  | nil => simp [vector,exponents,FreeGroup.lift_mk]
  | cons i l ih =>
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons,append,Pi.add_apply,ih h.2,repeats_at]
    by_cases e : j = i
    · subst j
      simp [h.1]
    · simp [e]

theorem represent_exact (x : Fin m → ℤ) : vector (represent x) = x := by
  funext j
  rw [represent,flatMap_at _ _ _ (List.nodup_finRange _)]
  simp

def answer (q : Table k m n) (x : Fin m → ℤ) := query (input q (represent x))

theorem decide_iff (q : Table k m n) (x : Fin m → ℤ) :
    (answer q x).1.isSome = true ↔ x ∈ lattice (exactWord q) := by
  rw [answer,(characterization _ _).1,represent_exact]

theorem code (q : Table k m n) (x : Fin m → ℤ) :
    queryCode (Encodable.encode (input q (represent x))) = answer q x ∧
    (acceptsCode (Encodable.encode (input q (represent x))) = true ↔
      x ∈ AddSubgroup.closure (↑(family q) : Set (Fin m → ℤ))) := by
  rw [acceptsCode,code_eq,exact_family]
  exact ⟨rfl,decide_iff q x⟩

theorem affirmative (q : Table k m n) (x : Fin m → ℤ) :
    x ∈ lattice (exactWord q) ↔
    ∃ w : List (Fin m × Bool), answer q x = (some (w.map Wire.erase),none) ∧
      exactWord q (FreeGroup.mk w) ∧ vector w = x ∧
        ∀ v : List (Fin m × Bool), exactWord q (FreeGroup.mk v) → vector v = x →
          w.length ≤ v.length := by
  have H := (characterization q (represent x)).2.1
  unfold WordAnswer at H
  rw [represent_exact] at H
  exact H

theorem negative (q : Table k m n) (x : Fin m → ℤ) :
    x ∉ lattice (exactWord q) ↔
    ∃ (r : ℕ) (t : Fin m → ZMod r), answer q x = (none,some (r,entriesOf t)) ∧ 2 ≤ r ∧
      Miss q x t ∧ ∀ d : ℕ, 2 ≤ d → ∀ t' : Fin m → ZMod d, Miss q x t' → r ≤ d := by
  have H := (characterization q (represent x)).2.2
  unfold CharAnswer at H
  rw [represent_exact] at H
  exact H

#print axioms affirmative
#print axioms negative
#print axioms code
end XG.Lat.Query
