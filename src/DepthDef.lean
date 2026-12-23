import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.GroupTheory.FreeGroup.Basic

namespace XG
noncomputable section
open scoped Pointwise
variable {G : Type} [Group G]

def diff (g : G) : MonoidAlgebra ℤ G := MonoidAlgebra.single g 1 - 1
def aug (G : Type) [Group G] : Submodule ℤ (MonoidAlgebra ℤ G) :=
  Submodule.span ℤ (Set.range (@diff G _))
def deep (s : ℕ) (g : G) : Prop := diff g ∈ (aug G)^s

end
end XG
