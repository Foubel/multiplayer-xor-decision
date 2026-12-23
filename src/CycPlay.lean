import CycDef
import Goals
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Spectral observables for the cyclic sum game. The clause wins when
the sum of the k answers is t(e), so the joint unitary has eigenvalue
ζ^t(e) on a perfect state. -/
namespace XG.Cyclic
noncomputable section

variable {k m n r : ℕ} [NeZero r]

abbrev root (x : ZMod r) : ℂ := ZMod.stdAddChar x

structure Play (k n r : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  v : V
  unit : ‖v‖ = 1
  U : Fin k → Fin n → V ≃ₗᵢ[ℂ] V
  power : ∀ i x, (U i x)^r = 1
  cross : ∀ i j, i ≠ j → ∀ x y, Commute (U i x) (U j y)

namespace Play
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (M : Play k n r V) (q : Table k m n) (t : Targets m r)
def joint (e : Fin m) : V ≃ₗᵢ[ℂ] V := ((List.finRange k).map fun i => M.U i (q i e)).prod
def err (e : Fin m) := ‖M.joint q e M.v - root (t e) • M.v‖
end Play

def Local {d : ℕ} (M : Play k n r (Space k d)) : Prop :=
  ∀ i x, ∃ A : Fin d → Fin d → ℂ, ∀ (v : Space k d) (a : BasisIdx k d),
    M.U i x v a = ∑ b, A (a i) b * v (Function.update a i b)

def AtDim (q : Table k m n) (t : Targets m r) (d : ℕ) : Prop :=
  0 < d ∧ ∃ M : Play k n r (Space k d), Local M ∧
    ∀ e, M.joint q e M.v = root (t e) • M.v

def TensorPerfect (q : Table k m n) (t : Targets m r) : Prop :=
  ∃ d, AtDim q t d

end
end XG.Cyclic
