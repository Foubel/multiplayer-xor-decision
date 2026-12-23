import CostWidth
import CostBuild
import CostTest

/-! Composition in the bounded-word program language. -/
namespace XG.RatPoly.Compile
open Bits Parse

def solve (k s : ℕ) :
    Solve k (width k s) (width_ok k s) (fun y => decideAt s y.q y.t) := by
  intro cm cq ct
  let g := env k (width k s) (width_ok k s)
  let p : Build.Params g k s (@Game.m k) :=
    ⟨fun y => width_size k s y.m_le, fun y => width_cap k s y.wire.length, cm⟩
  have hq (y : Game k) (i : Fin k) (e : Fin y.m) :
      (y.q i e).val < 2 ^ g.w y := by
    refine (y.q i e).isLt.trans_le (y.hn.trans (Nat.pow_le_pow_right (by decide) ?_))
    change y.h ≤ width k s y.wire.length
    have := width_ok k s y.wire.length
    have := y.h_le
    omega
  have hw (y : Game k) : 2 * budget k y.m s + 4 ≤ g.w y := width_budget _ _ y.m_le
  let cb := budget_code k s (@Game.m k) cm (fun y => by change budget k y.m s ≤ g.w y; have := hw y; omega)
  exact C.kernel (fun y : Game k => (cols k y.m s).length) (fun y => budget k y.m s)
    (fun y j i => (gram y.q s j i).natAbs) (fun y => labels k s y.t)
    (fun _ => budget_pos _ _ _) (fun y => gram_lt_modulus y.q s)
    (fun y => width_cols k s y.m_le) hw (Build.size p) cb
    (Build.matrix p (@Game.q k) hq cq) (Build.vector p (@Game.t k) ct)

#print axioms solve
end XG.RatPoly.Compile
