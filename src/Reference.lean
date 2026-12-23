import PvmLarge
/-! Equations (2.3) to (2.8) of Bene Watts and Helton in observer notation. -/
namespace XG.Ref
noncomputable section
universe u

variable {k m n : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure Obs (k n : ℕ) (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  ψ : V
  unit : ‖ψ‖ = 1
  X : Fin k → Fin n → V →L[ℂ] V
  adj : ∀ i j x y, inner ℂ (X i j x) y = inner ℂ x (X i j y)
  sq : ∀ i j, X i j * X i j = 1
  cross : ∀ i j, i ≠ j → ∀ a b, Commute (X i a) (X j b)

namespace Obs
variable (M : Obs k n V) (q : Table k m n) (t : Targets m)

def joint (e : Fin m) : V →L[ℂ] V :=
  ((List.finRange k).map (fun i => M.X i (q i e))).prod

def sign (a : ZMod 2) : ℂ := (-1 : ℂ) ^ a.val

def clause (e : Fin m) : ℂ :=
  1/2 + 1/2 * inner ℂ M.ψ (sign (t e) • M.joint q e M.ψ)

def score : ℂ :=
  1/2 + (1 / (2 * (m : ℂ))) *
    ∑ e, inner ℂ M.ψ (sign (t e) • M.joint q e M.ψ)

def perfect : Prop :=
  ∀ e, sign (t e) • M.joint q e M.ψ = M.ψ

end Obs

def scores (q : Table k m n) (t : Targets m) : Set ℝ :=
  {z | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
          (_ : CompleteSpace V) (M : Obs k n V), M.score q t = (z : ℂ)}

def perfect (q : Table k m n) (t : Targets m) : Prop :=
  ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : Obs k n V), M.perfect q t

end
end XG.Ref
