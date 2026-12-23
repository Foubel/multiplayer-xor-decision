import Witness

/- Use one clause index for each question occurring in a player's column.
   No choice of a default clause is needed for unused questions. -/
namespace XG.Size
variable {k m n : ℕ}

theorem shrink (q : Table k m n) (t : Targets m) (hv : Valid q t) :
    ∃ q' : Table k m m, Valid q' t ∧ ∀ d, Witness q' t d → Witness q t d := by
  let used (i : Fin k) (x : Fin n) : Prop := ∃ e, q i e = x
  have occurs (i : Fin k) (e : Fin m) : used i (q i e) := ⟨e, rfl⟩
  let q' : Table k m m := fun i e => (occurs i e).choose
  have undo (i : Fin k) : q i ∘ q' i = q i :=
    funext fun e => (occurs i e).choose_spec
  refine ⟨q', ?_, ?_⟩
  · intro w hw
    apply hv
    intro i
    have H := congrArg (FreeGroup.map (q i)) (hw i)
    rwa [FreeGroup.map.comp, undo, map_one] at H
  · rintro d ⟨hd, s, hs, c, hc⟩
    classical
    let r : Switch k n d := fun i x => if h : used i x then s i h.choose else id
    have hr (i : Fin k) (e : Fin m) : r i (q i e) = s i (q' i e) := by
      unfold r
      rw [dite_eq_left (occurs i e)]
    refine ⟨hd, r, ?_, c, hc.1, ?_⟩
    · intro i x a
      unfold r
      split
      · exact hs _ _ _
      · rfl
    · intro e x
      simp only [hr]
      exact hc.2 e x

#print axioms shrink
end XG.Size
