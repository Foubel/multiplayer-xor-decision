import CayWordUniversal

/-! For every clause list, forgetting the signs and then putting alternating
signs back in preserves a successful refutation and its length. -/
namespace XG.BWH
open Cayley.Word

variable {k m n : ℕ}

/-- An unsigned list of clause indices. Each player's questions cancel in
adjacent equal pairs and the target parity is odd. Repetitions are allowed. -/
def Refutes (q : Table k m n) (t : Targets m) (l : List (Fin m)) : Prop :=
  (∀ i, Cayley.Cancels (l.map (q i))) ∧ (l.map t).sum = 1

variable (q : Table k m n) (t : Targets m)

theorem score_word (u : List (Fin m × Bool)) :
    (score t (FreeGroup.mk u)).toAdd = ((u.map Prod.fst).map t).sum := by
  induction u with
  | nil => rw [← FreeGroup.one_eq_mk, map_one]; rfl
  | cons p u ih =>
    obtain ⟨e,s⟩ := p
    have hz : (score t (marked s e)).toAdd = t e := by
      have hn : ∀ a : ZMod 2, -a = a := by decide
      cases s <;> simp [marked, score, hn]
    rw [mk_cons, map_mul, toAdd_mul, hz, ih, List.map_cons, List.map_cons, List.sum_cons]

theorem score_ne_iff (u : List (Fin m × Bool)) :
    score t (FreeGroup.mk u) ≠ 1 ↔ ((u.map Prod.fst).map t).sum = 1 := by
  have hn : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide
  rw [← Multiplicative.toAdd.injective.ne_iff, score_word, toAdd_one, hn]

theorem score_alternating (s : Bool) (l : List (Fin m)) :
    (score t (alternating s l)).toAdd = (l.map t).sum := by
  rw [alternating, score_word, forget_orient]

theorem erase_signs (u : List (Fin m × Bool))
    (h : exactWord q (FreeGroup.mk u)) (hs : score t (FreeGroup.mk u) ≠ 1) :
    Refutes q t (u.map Prod.fst) := by
  refine ⟨fun i => ?_, (score_ne_iff t u).mp hs⟩
  have hr := h i
  rw [FreeGroup.map.mk] at hr
  simpa only [List.map_map, Function.comp_def] using forget_one hr

theorem alternating_iff (s : Bool) (l : List (Fin m)) :
    Refutes q t l ↔ exactWord q (alternating s l) ∧ score t (alternating s l) ≠ 1 := by
  have h : exactWord q (alternating s l) ↔ ∀ i, Cayley.Cancels (l.map (q i)) := by
    simp only [exactWord, alt_map, alt_one_iff]
  rw [h, alternating, score_ne_iff, forget_orient]
  rfl

theorem signed_iff (l : List (Fin m)) :
    Refutes q t l ↔ ∃ u : List (Fin m × Bool), u.map Prod.fst = l ∧
      exactWord q (FreeGroup.mk u) ∧ score t (FreeGroup.mk u) ≠ 1 := by
  constructor
  · intro h
    exact ⟨orient true l, forget_orient _ _, (alternating_iff q t true l).mp h⟩
  · rintro ⟨u,rfl,hu,hs⟩
    exact erase_signs q t u hu hs

theorem invalid_iff :
    ¬ Valid q t ↔ ∃ l, Refutes q t l := by
  constructor
  · intro hn
    by_contra he
    apply hn
    rintro ⟨u⟩ hu
    by_contra hs
    exact he ⟨_, erase_signs q t u hu hs⟩
  · rintro ⟨l,h⟩ hv
    obtain ⟨hu,hs⟩ := (alternating_iff q t true l).mp h
    exact hs (hv _ hu)

theorem refutes_iff_universal (l : List (Fin m)) :
    Refutes q t l ↔ (∀ i, Cayley.InvolutionIdentity (l.map (q i))) ∧ (l.map t).sum = 1 := by
  simp only [Refutes, Cayley.cancels_iff_identity]

variable {q t} {l : List (Fin m)}

theorem Refutes.nonempty (h : Refutes q t l) : l ≠ [] := by
  rintro rfl
  simpa using h.2

theorem Refutes.even (h : Refutes q t l) (hk : 0 < k) : Even l.length := by
  simpa only [List.length_map] using (h.1 ⟨0,hk⟩).even

#print axioms invalid_iff
#print axioms alternating_iff
#print axioms signed_iff

end XG.BWH
