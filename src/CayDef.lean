import Lattices
import Mathlib.GroupTheory.Sylow

/-! The two Cayley columns through g are (false,g) and (true,g).
Only (true,1) carries the nonzero bit. -/
namespace XG.Cayley
noncomputable section
open scoped Classical
variable {G : Type} [Group G]

def questions (a : G) (z : Bool × G) : G := if z.1 then z.2*a else z.2

def target (z : Bool × G) : ZMod 2 := if z = (true,1) then 1 else 0

def sign : FreeGroup (Bool × G) →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun z => Multiplicative.ofAdd (target z)

@[simp] theorem sign_of (z : Bool × G) :
    sign (FreeGroup.of z) = Multiplicative.ofAdd (target z) := by
  simp [sign]

theorem sign_exp [DecidableEq G] (v : FreeGroup (Bool × G)) :
    (sign v).toAdd = ((exponents _ v).toAdd (true,1) : ZMod 2) := by
  induction v using FreeGroup.induction_on with
  | one => simp
  | of z => by_cases h : z = (true,1) <;> simp [target, exponents, h, eq_comm]
  | inv_of z => by_cases h : z = (true,1) <;> simp [target, exponents, h, eq_comm]
  | mul _ _ i j => simp [i,j]
end
end XG.Cayley
