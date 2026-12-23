import EraseWalk

/-! Search on the original alphabet. The expansion is used for
a decision test and an effective matching predicate. -/
namespace XG.Marked
open XG.LiftRun
open Wire (Word)

def stage (a : Raw) (d : ℕ) : Option Word :=
  Filter.find a (source a) (fun v => decide (Matches a v)) d

theorem stage_eq (a : Raw) (d : ℕ) : stage a d =
    (Size.Enum.rows (alphabet a.2.1) d).find? fun v => decide (Matches a v) := by
  apply Filter.find_eq
  intro v hv i hi
  exact Filter.agree a i v (of_decide_eq_true hv) hi

def check (a : Raw) := if Valid a then PermSearch.test (growRaw a) else false

theorem check_solve (a : Raw) :
    check a = if Valid a then (solveAny (growRaw a)).isSome else false := by
  have E : PermSearch.test (growRaw a) = (solveAny (growRaw a)).isSome := by
    apply Bool.eq_iff_iff.mpr
    rw [PermSearch.test_iff, LiftRun.has_iff, solveAny_iff]
  rw [check,E]

def Has (a : Raw) := ∃ d, (stage a d).isSome = true
end XG.Marked
