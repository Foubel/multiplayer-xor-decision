import CycPvmBase

/-! Interface for adjoining one measurement register. The diagonal
extension preserves products, sums, self-adjointness and positivity. -/
namespace XG.Cyclic
noncomputable section

def Sym {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (A : V →L[ℂ] V) :=
  ∀ x y, inner ℂ (A x) y = inner ℂ x (A y)
def Good {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (A : V →L[ℂ] V) :=
  ∀ x, 0 ≤ (inner ℂ x (A x)).re

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {r : ℕ} [NeZero r]

structure SingleDilation (S : ZMod r → V →L[ℂ] V) (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] where
  embed : V →ₗᵢ[ℂ] W
  diag : (V →L[ℂ] V) →+* (W →L[ℂ] W)
  Q : ZMod r → W →L[ℂ] W
  pvm : Projections Q
  adj : ∀ A, Sym A → Sym (diag A)
  pos : ∀ A, Good A → Good (diag A)
  act : ∀ A v, diag A (embed v) = embed (A v)
  comp : ∀ a x y, inner ℂ (embed x) (Q a (embed y)) =
    inner ℂ x (S a (S a y))
  cross : ∀ A, (∀ a, Commute (S a) A) → ∀ a, Commute (Q a) (diag A)

universe u

def BlockLemma : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {r : ℕ} [NeZero r] (S : ZMod r → V →L[ℂ] V), (∀ a, Sym (S a)) →
    (∑ a, S a * S a) = 1 →
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W), Nonempty (SingleDilation S W)

end
end XG.Cyclic
