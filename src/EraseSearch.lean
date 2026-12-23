import EraseSpec

/-! Always minimize on the original alphabet. A solution in the larger
alphabet only certifies that this length search can terminate. -/
namespace XG.Marked
open XG.LiftRun (Raw alphabet alphabet_mem Legal)
open XG.Wire (Word)
variable (a : Raw)

theorem stage_sound {d : ℕ} {v : Word} (hv : stage a d = some v) :
    v.length = d ∧ Matches a v := by
  rw [stage_eq] at hv
  have h := List.find?_some hv
  exact ⟨(Size.Enum.rows_shape (List.mem_of_find?_eq_some hv)).1,
    of_decide_eq_true h⟩

theorem stage_complete {v : Word} (hv : Matches a v) :
    (stage a v.length).isSome = true := by
  have hm := Size.Enum.rows_mem v.get fun i => alphabet_mem (v.get i) (hv.1 _ (List.get_mem _ _))
  rw [List.ofFn_get] at hm
  rw [stage_eq,List.find?_isSome]
  exact ⟨v,hm,decide_eq_true hv⟩

theorem has_iff : Has a ↔ ∃ v, Matches a v := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp h
    exact ⟨v,(stage_sound a hv).2⟩
  · rintro ⟨v,hv⟩
    exact ⟨v.length,stage_complete a hv⟩

variable (h : Has a)

def first : ℕ := Nat.find h

theorem at_first : (stage a (first a h)).isSome = true := Nat.find_spec h

theorem before {d : ℕ} (hd : d < first a h) : (stage a d).isSome = false :=
  Bool.eq_false_iff.mpr (fun e => (Nat.not_le_of_lt hd) (Nat.find_min' h e))

def seek : Word := (stage a (first a h)).get (at_first a h)

theorem seek_eq : stage a (first a h) = some (seek a h) :=
  (Option.some_get (at_first a h)).symm

theorem seek_spec : Matches a (seek a h) ∧
    ∀ v, Matches a v → (seek a h).length ≤ v.length := by
  obtain ⟨hl,hg⟩ := stage_sound a (seek_eq a h)
  refine ⟨hg,fun v hv => ?_⟩
  rw [hl]
  exact Nat.find_min' h (stage_complete a hv)

end XG.Marked
