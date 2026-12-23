import LiftRace
import LiftPermSearch

/-! No external promise. The total routine using permutations agrees
on all raw inputs with the computable search on encoded lists, and
has the very same result as the earlier promised procedure whenever
the depth promise holds. -/
namespace XG.LiftRun
open Wire (erase Word)
variable {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)

theorem fast_eq (a : Raw) : PermSearch.find a = Race.liftWord a := by
  rw [Race.agrees,PermSearch.find]
  by_cases h : Has a
  · rw [Allowed.extract,dite_eq_left ((PermSearch.test_iff a).mpr h),Allowed.extract,
      dite_eq_left ((Race.isSome_iff a).mpr h)]
  · rw [Allowed.extract,dite_eq_right (mt (PermSearch.test_iff a).mp h),Allowed.extract,
      dite_eq_right (mt (Race.isSome_iff a).mp h)]

def solveAny (a : Raw) : Option Word := PermSearch.find a

def anyCode := viaCode solveAny

theorem solveAnyC : Computable solveAny :=
  Race.liftWordC.of_eq fun a => (fast_eq a).symm

theorem anyCodeC : Computable anyCode := viaCode_computable solveAnyC

theorem anyCode_pack :
    anyCode (Encodable.encode (pack q t w)) = solveAny (pack q t w) := by
  rw [anyCode,viaCode,(canonical_iff _ _).mpr rfl]

theorem solveAny_iff (a : Raw) :
    (solveAny a).isSome = true ↔ OK a ∧ ∃ v, Good a v := by
  rw [solveAny,fast_eq,Race.isSome_iff,has_iff]

theorem correct (ht : 2 ≤ t) : Reports q t w (solveAny (pack q t w)) :=
  reports_of_test q t w ht PermSearch.test _ ((PermSearch.test_iff _).trans (has_pack q t w ht))

theorem agrees_on_two :
    solveAny (pack q 2 w) = solveTwo (pack q 2 w) :=
  reports_unique q 2 w (correct q 2 w le_rfl)
    (reports_of_test q 2 w le_rfl acceptsTwo _ (acceptsTwo_pack q w))

theorem agrees_on_deep (ht : 2 ≤ t) (hw : deepWord q (Grid.bound k t) (FreeGroup.mk w)) :
    solveAny (pack q t w) = some ((run q t w ht hw).map erase) := by
  rw [solveAny,PermSearch.find,Allowed.extract_iff]
  exact ⟨(PermSearch.test_iff _).mpr (has_of_lifting q t w ht hw),search_run q t w ht hw⟩

theorem decode_domain (x : ℕ) :
    (anyCode x).isSome = true ↔ ∃ (k m n : ℕ) (q : Table k m n) (t : ℕ) (w : Letters m),
      Encodable.encode (pack q t w) = x ∧ 2 ≤ t ∧ ∃ v, Solves q t w v := by
  constructor
  · intro h
    unfold anyCode viaCode at h
    cases he : canonical (α := Raw) x with
    | none => rw [he] at h; contradiction
    | some a =>
      rw [he] at h
      obtain ⟨hok,hw⟩ := (solveAny_iff a).mp h
      let p := Wire.table (data a) hok.2.1
      let u := typed a hok.2.2
      have e : pack p (target a) u = a := pack_table a hok
      refine ⟨_,_,_,p,target a,u,?_,hok.1,(has_pack p (target a) u hok.1).mp ?_⟩
      · rw [e]; exact (canonical_iff _ _).mp he
      · rw [e,has_iff]; exact ⟨hok,hw⟩
  · rintro ⟨k,m,n,q,t,w,rfl,ht,h⟩
    rw [anyCode_pack]
    exact (correct q t w ht).1.mpr h

theorem unpromised :
    Computable anyCode ∧
    Tape.TapeFunction (fun a => Encodable.encode (anyCode a)) ∧
    Tape.Decides (fun a => (anyCode a).isSome) ∧
    ∀ {k m n} (q : Table k m n) (t : ℕ) (w : Letters m), 2 ≤ t →
      let a := pack q t w
      let v := anyCode (Encodable.encode a)
      Reports q t w v ∧
      (v = none ↔ ∃ y, Book.Test a y) ∧
      (v = none ↔ ∃ d, negAt q t w d = true) ∧
      (∀ h : 2 ≤ t, ∀ hw : deepWord q (Grid.bound k t) (FreeGroup.mk w),
        v = some ((run q t w h hw).map erase)) := by
  refine ⟨anyCodeC,Tape.simulate (Computable.encode.comp anyCodeC),
    Tape.decide (Primrec.option_isSome.to_comp.comp anyCodeC),?_⟩
  intro k m n q t w ht
  dsimp only
  rw [anyCode_pack]
  have h := correct q t w ht
  have hn := (Option.not_isSome_iff_eq_none (o := solveAny (pack q t w))).symm.trans (not_congr h.1)
  exact ⟨h,hn.trans (Book.alternatives q t w ht),
    hn.trans (PermSearch.negative q t w ht),agrees_on_deep q t w⟩

#print axioms unpromised
#print axioms decode_domain
end XG.LiftRun
