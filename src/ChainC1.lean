import ChainDim
import AugC1

/-!
The abelian obstruction vanishes for every connected degreewise free
simplicial group. The Fox calculation with coinvariants allows arbitrary
images of letters under the simplicial operators.
-/

namespace XG.SimpOps
variable {B : ℕ → Type} [∀ n, Group (B n)] (F : SimpOps B)

/-- (C1) without compatibility restrictions on free bases. -/
theorem c1 [∀ n, IsFreeGroup (B n)] : F.C1 :=
  F.c1_of_hdim (Chain.hdim F)

/-- Version with a supplied free basis in every degree. -/
theorem c1_of_free_basis [IsFreeGroup (B 0)] {ι : ℕ → Type}
    (b : ∀ n, FreeGroupBasis (ι n) (B n)) : F.C1 := by
  have : ∀ n, IsFreeGroup (B n) := fun n => (b n).isFreeGroup
  exact F.c1

/-- Specialisation to reduced free simplicial groups on pointed sets. -/
theorem c1_of_basis [IsFreeGroup (B 0)] {ι : ℕ → Type}
    (b : ∀ n, FreeGroupBasis (ι n) (B n))
    (_hd : ∀ n i, i ≤ n+1 → ∀ x, F.d n i (b (n+1) x) = 1 ∨
      ∃ y, F.d n i (b (n+1) x) = b n y) : F.C1 :=
  F.c1_of_free_basis b

end XG.SimpOps
