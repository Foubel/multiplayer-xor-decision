import LiftRunSeek
import XorMain

/-! A typed executable lift. The bound only occurs inside the erased
premise. The result minimizes length among all lifts of the same readings. -/
namespace XG.LiftRun
open Wire (erase)
variable {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)

theorem has_pack (ht : 2 ≤ t) :
    Has (pack q t w) ↔ ∃ v, Solves q t w v := by
  rw [has_iff,and_iff_right (pack_ok q t w ht)]
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨typed (pack q t w) hv.1,(good_pack q t w ht _).mp ?_⟩
    exact Eq.mpr (congrArg (Good _) (erase_typed (pack q t w) hv.1)) hv
  · rintro ⟨v,hv⟩
    exact ⟨_,(good_pack q t w ht v).mpr hv⟩

theorem search_pack (ht : 2 ≤ t) :
    (search (pack q t w)).Dom ↔ ∃ v, Solves q t w v := by
  rw [search_dom,← has_iff,has_pack q t w ht]

variable (ht : 2 ≤ t) (hw : deepWord q (Grid.bound k t) (FreeGroup.mk w))

theorem has_of_lifting (ht : 2 ≤ t) (hw : deepWord q (Grid.bound k t) (FreeGroup.mk w)) :
    Has (pack q t w) := by
  obtain ⟨g,hg,he⟩ := XG.lifting.2 q t ht (FreeGroup.mk w) hw
  refine (has_pack q t w ht).mpr ⟨g.toWord,?_⟩
  rw [Solves,FreeGroup.mk_toWord]
  exact ⟨hg,he⟩

def run : Letters m :=
  typed (pack q t w) (seek_spec _ (has_of_lifting q t w ht hw)).2.1.1

theorem run_erase :
    (run q t w ht hw).map erase = seek _ (has_of_lifting q t w ht hw) :=
  erase_typed (pack q t w) (seek_spec _ (has_of_lifting q t w ht hw)).2.1.1

theorem run_spec : Solves q t w (run q t w ht hw) ∧
    ∀ v, Solves q t w v → (run q t w ht hw).length ≤ v.length := by
  obtain ⟨_,hs,hm⟩ := seek_spec _ (has_of_lifting q t w ht hw)
  constructor
  · rw [← good_pack q t w ht,run_erase]
    exact hs
  · intro v hv
    have e := hm _ ((good_pack q t w ht v).mpr hv)
    rwa [← run_erase,List.length_map,List.length_map] at e

theorem run_reduced :
    FreeGroup.reduce (run q t w ht hw) = run q t w ht hw := by
  obtain ⟨hs,hm⟩ := run_spec q t w ht hw
  apply FreeGroup.reduce.red.sublist.eq_of_length
  refine le_antisymm FreeGroup.reduce.red.length_le (hm _ ?_)
  rw [Solves,← FreeGroup.toWord_mk,FreeGroup.mk_toWord]
  exact hs

theorem search_run :
    search (pack q t w) = Part.some ((run q t w ht hw).map erase) := by
  rw [run_erase,search_eq _ (has_of_lifting q t w ht hw)]

#print axioms search_pack
#print axioms run_spec
#print axioms search_run
end XG.LiftRun
