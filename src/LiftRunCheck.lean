import LiftRunCore
import LiftRunCut

/-! The promise can be checked uniformly. The capped threshold never
exceeds the input length plus one, even when the exact bound would be
infeasible to materialize. -/
namespace XG.LiftRun
open Wire (erase)
variable (a : Raw)

def threshold : ℕ := Cut.bound ((source a).length+1) a.1 (target a)

theorem threshold_eq :
    threshold a = min ((source a).length+1) (Grid.bound a.1 (target a)) :=
  Cut.bound_eq _ _ _

theorem threshold_le : threshold a ≤ (source a).length+1 := by
  rw [threshold_eq]
  exact min_le_left _ _

def Promise : Prop := OK a ∧
  ∀ i < a.1, depth (threshold a) (Wire.read (data a) (source a) i) = true

instance : Decidable (Promise a) := by unfold Promise; infer_instance

def test : Bool := decide (Promise a)

theorem test_iff : test a = true ↔ Promise a := by simp [test]

theorem read_cap (i : ℕ) :
    depth (threshold a) (Wire.read (data a) (source a) i) = true ↔
      FreeGroup.mk (Wire.read (data a) (source a) i) ∈
        delta (FreeGroup ℕ) (Grid.bound a.1 (target a)) := by
  have he : (Wire.read (data a) (source a) i).length = (source a).length := List.length_map _
  have hl : (FreeGroup.reduce (Wire.read (data a) (source a) i)).length < (source a).length+1 :=
    Nat.lt_succ_of_le (FreeGroup.reduce.red.length_le.trans he.le)
  rw [threshold_eq,depth_cap _ _ _ hl,depth_delta]

theorem promise_iff (h : OK a) (w : Letters a.2.1) (hw : w.map erase = source a) :
    Promise a ↔ deepWord (Wire.table (data a) h.2.1)
      (Grid.bound a.1 (target a)) (FreeGroup.mk w) := by
  have ht := h.1.trans (Grid.bound_ge a.1 (target a))
  have eq (i : Fin a.1) :
      depth (threshold a) (Wire.read (data a) (source a) i) = true ↔
        deep (Grid.bound a.1 (target a))
          (FreeGroup.map (Wire.table (data a) h.2.1 i) (FreeGroup.mk w)) := by
    have ep := projected a h.2.1 w i
    rw [hw] at ep
    rw [read_cap,ep,erase_delta,delta_deep (by omega : 0 < Grid.bound a.1 (target a))]
  rw [Promise,and_iff_right h]
  exact ⟨fun hp i => (eq i).mp (hp i i.isLt),fun hp i hi => (eq ⟨i,hi⟩).mpr (hp _)⟩

theorem promise_has (h : Promise a) : Has a := by
  let w := typed a h.1.2.2
  have he : w.map erase = source a := erase_typed a h.1.2.2
  have hw := (promise_iff a h.1 w he).mp h
  obtain ⟨g,hg,hq⟩ := XG.lifting.2 _ _ h.1.1 _ hw
  refine (has_iff a).mpr ⟨h.1,_,(good_iff a h.1 w he g.toWord).mpr ?_⟩
  rw [Solves,FreeGroup.mk_toWord]
  exact ⟨hg,hq⟩

variable {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)

theorem promise_pack (ht : 2 ≤ t) :
    Promise (pack q t w) ↔ deepWord q (Grid.bound k t) (FreeGroup.mk w) := by
  have e := promise_iff _ (pack_ok q t w ht) w rfl
  rw [table_pack] at e
  exact e

theorem test_spec (ht : 2 ≤ t) :
    test (pack q t w) = true ↔ deepWord q (Grid.bound k t) (FreeGroup.mk w) :=
  (test_iff _).trans (promise_pack q t w ht)

namespace PR
open Primrec

theorem thresholdP : Primrec threshold :=
  (nat_min.comp (succ.comp (list_length.comp sourceP))
    (Grid.primrec_bound.comp fst targetP)).of_eq fun _ => (threshold_eq _).symm

theorem promiseP : PrimrecPred Promise := by
  unfold Promise
  refine .and okP (Wire.PR.bounded fst ?_)
  exact Primrec.eq.comp (primrec_depth.comp (thresholdP.comp fst)
    (Wire.PR.readP (dataP.comp fst) (sourceP.comp fst) snd)) (const true)

end PR

theorem primrec_test : Primrec test := PR.promiseP.decide

#print axioms test_spec
#print axioms primrec_test
#print axioms promise_has

end XG.LiftRun
