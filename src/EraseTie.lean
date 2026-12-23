import EraseExample

/-! Source preference on ties. The six-letter optimum in the example
is attainable by running the ordinary solver on the reduced input. -/
namespace XG.LiftRun
open Wire (erase)
variable {k m n : ℕ}

theorem prefers_source (q : Table k m n) (t : ℕ) (w : Letters m) (ht : 2 ≤ t)
    (hw : Optimal q t w w) :
    solveAny (pack q t w) = some (w.map erase) := by
  let a := pack q t w
  have ha : Has a := (has_pack q t w ht).mpr ⟨_,hw.1⟩
  have hs : Good a (source a) := (good_pack q t w ht w).mpr hw.1
  have hmin : (source a).length ≤ first a ha := by
    obtain ⟨v,hv,h⟩ := typed_optimal q t w ht ha
    have e : (v.map erase).length = first a ha := hv ▸
      (stage_sound a (seek_eq a ha)).2.1
    change (w.map erase).length ≤ _
    rw [←e,List.length_map,List.length_map]
    exact hw.2.2 _ h.1
  have he : (source a).length = first a ha :=
    le_antisymm hmin (Nat.find_min' ha (stage_complete a (pack_ok q t w ht) hs))
  have hg : seek a ha = source a := by
    have eq := seek_eq a ha
    have hp : Possible a (first a ha) := he ▸ possible a hs
    rw [stage,ite_eq_left ⟨pack_ok q t w ht,hp⟩,ite_eq_left ⟨he,hs⟩] at eq
    exact (Option.some.inj eq).symm
  rw [solveAny, PermSearch.find, Allowed.extract_iff]
  exact ⟨(PermSearch.test_iff a).mpr ha, (search_eq a ha).trans (congrArg Part.some hg)⟩

end XG.LiftRun

namespace XG.Marked.Example

theorem attained :
    FreeGroup.reduce (wrap w) = z ∧
    LiftRun.solveAny (LiftRun.pack (grow q) 2 z) = some (z.map Wire.erase) ∧
    (Pointed.erase (tagEquiv 3) (FreeGroup.mk z)).toWord = w ∧
    Solves q 2 w w ∧ ¬ Optimal q 2 w w := by
  have h : LiftRun.Optimal (grow q) 2 z z := by
    have g := long
    unfold LiftRun.Optimal LiftRun.Solves at g ⊢
    rwa [shift] at g
  refine ⟨?_,LiftRun.prefers_source _ _ _ le_rfl h,loss.2.1,loss.2.2.1,loss.2.2.2.2.2.2⟩
  rw [←FreeGroup.toWord_mk,shift,FreeGroup.toWord_mk,h.2.1]

#print axioms attained
end XG.Marked.Example
