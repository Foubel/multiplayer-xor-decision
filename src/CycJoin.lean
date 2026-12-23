import CycVector
import CycDecision
import CycParseDef
import CostWidth

/-! Sharing the Gram program with XOR. The extra polynomial factor in
the width pays for the modulus supplied by the tape. -/
namespace XG.Cyclic.Compile
open Bits XG.Cyclic.Parse
open XG.RatPoly (budget cols gram gram_lt_modulus budget_pos)

def width (k s l : ℕ) := RatPoly.Compile.factor k s * (l+2)^(RatPoly.Compile.power k s + 1)

theorem width_mul (k s l : ℕ) :
    width k s l = RatPoly.Compile.width k s l * (l+2) := by
  rw [width,pow_succ,RatPoly.Compile.width,Nat.mul_assoc]

theorem wider (k s l : ℕ) : RatPoly.Compile.width k s l ≤ width k s l := by
  rw [width_mul]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem width_ok (k s l : ℕ) : k + 3*l + 8 ≤ width k s l :=
  (RatPoly.Compile.width_ok k s l).trans (wider k s l)

theorem width_budget (k s : ℕ) (y : Game k) :
    2 * (y.h * budget k y.m s) + 4 ≤ width k s y.wire.length := by
  rw [width_mul]
  apply le_trans _ (Nat.mul_le_mul_right _ (RatPoly.Compile.width_budget k s y.m_le))
  have hl := Nat.mul_le_mul_right (budget k y.m s) y.h_le
  nlinarith

def solve (k s : ℕ) :
    Solve k (width k s) (width_ok k s) (fun y => Cyclic.decideAt s y.q y.t) := by
  intro cm cr ch cq ct
  let g := env k (width k s) (width_ok k s)
  let p : RatPoly.Build.Params g k s (@Game.m k) :=
    ⟨fun y => (RatPoly.Compile.width_size k s y.m_le).trans (wider k s _),
     fun y => (RatPoly.Compile.width_cap k s y.wire.length).trans (wider k s _), cm⟩
  have hd (y : Game k) : 2 * y.h + 2 ≤ g.w y := by
    change 2 * y.h + 2 ≤ width k s y.wire.length
    have := width_ok k s y.wire.length
    have := y.h_le
    omega
  have hq (y : Game k) (i : Fin k) (e : Fin y.m) :
      (y.q i e).val < 2 ^ g.w y :=
    (y.q i e).isLt.trans_le (y.hn.trans (Nat.pow_le_pow_right (by decide)
      (by have := hd y; omega)))
  let cb := RatPoly.Compile.budget_code k s (@Game.m k) cm (fun y => by
    change budget k y.m s ≤ width k s y.wire.length
    have := RatPoly.Compile.width_budget k s y.m_le
    have := wider k s y.wire.length
    omega)
  exact C.cycKernel (fun y : Game k => (cols k y.m s).length) (@Game.r k)
    (fun y => budget k y.m s) (@Game.h k)
    (fun y j i => (gram y.q s j i).natAbs) (fun y => Cyclic.labels k s y.t)
    Game.hr (fun _ => budget_pos _ _ _) Game.hrh
    (fun y j i => (gram_lt_modulus y.q s j i).trans_le (Nat.pow_le_pow_left y.hr _))
    (fun y => (RatPoly.Compile.width_cols k s y.m_le).trans (wider k s _))
    (width_budget k s) (RatPoly.Build.size p) cr cb ch
    (RatPoly.Build.matrix p (@Game.q k) hq cq)
    (Cyclic.Build.vector p (@Game.r k) (@Game.h k) (@Game.t k) Game.hrh hd cr ct)

#print axioms solve
end XG.Cyclic.Compile
