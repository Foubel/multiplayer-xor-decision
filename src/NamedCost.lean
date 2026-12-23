import CostCanonical
import LiftRunScope

/-! A concrete calibration of the certified width, even with one
question and one clause. A width budget is not a time lower bound
on every possible implementation. -/
namespace XG.RatPoly.Compile

theorem three_parameters : A 3 = 2^44 + 2572 ∧ B 3 = 44 := by
  rw [A,B,degree,LiftRun.bound_three]
  decide

theorem three_width (q : Table 3 1 1) (t : Targets 1) (hm : 0 < 1) :
    let l := (canonical q t hm).wire.length
    l = 10 ∧ A 3 * (l+2)^B 3 = (2^44+2572)*12^44 ∧
      2^198 < A 3 * (l+2)^B 3 := by
  dsimp only
  rw [canonical_length,three_parameters.1,three_parameters.2]
  decide

#print axioms three_width
end XG.RatPoly.Compile
