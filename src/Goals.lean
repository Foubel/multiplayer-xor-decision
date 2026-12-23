import Words
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Specifications for arbitrary finite tables of complete XOR clauses. -/
namespace XG
variable {k m n : ℕ}
noncomputable section

def phase (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

/-- Binary projective measurements in the equivalent form of unitary
involutions. The two projections are (I+U)/2 and (I-U)/2. -/
structure Play (k n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  v : V
  unit : ‖v‖ = 1
  U : Fin k → Fin n → V ≃ₗᵢ[ℂ] V
  square : ∀ i x, U i x * U i x = 1
  cross : ∀ i j, i ≠ j → ∀ x y, Commute (U i x) (U j y)

namespace Play
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (M : Play k n V) (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)
def joint (e : Fin m) : V ≃ₗᵢ[ℂ] V := ((List.finRange k).map fun i => M.U i (q i e)).prod
def err (e : Fin m) := ‖M.joint q e M.v - phase (t e) • M.v‖
def loss := ∑ e, p e * (M.err q t e)^2 / 4
def win := 1 - M.loss q t p
end Play

variable (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)
def Law (p : Fin m → ℝ) : Prop := (∀ e, 0 < p e) ∧ ∑ e, p e = 1
def outcomes : Set ℝ :=
  {x | ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : Play k n V), M.win q t p = x}

def commutingValue := sSup (outcomes q t p)

abbrev BasisIdx (k d : ℕ) := Fin k → Fin d
abbrev Space (k d : ℕ) := EuclideanSpace ℂ (BasisIdx k d)

/-- The entries of every local observable act on its own tensor coordinate.
Dimension may be enlarged uniformly by direct sums on unused local indices. -/
def Local {d : ℕ} (M : Play k n (Space k d)) : Prop :=
  ∀ i x, ∃ A : Fin d → Fin d → ℂ, ∀ (v : Space k d) (a : BasisIdx k d),
    M.U i x v a = ∑ b, A (a i) b * v (Function.update a i b)

def TensorPerfect : Prop :=
  ∃ (d : ℕ), 0 < d ∧ ∃ M : Play k n (Space k d), Local M ∧
    ∀ e, M.joint q e M.v = phase (t e) • M.v

def FiniteRealization : Prop :=
  ∀ {k m n} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ),
    Law p → (commutingValue q t p = 1 ↔ TensorPerfect q t)

def Decides (f : Algorithm) : Prop :=
  ∀ {k m n} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ),
    Law p → ((f q t = true ↔ commutingValue q t p = 1) ∧
             (f q t = true ↔ TensorPerfect q t))

end
end XG
