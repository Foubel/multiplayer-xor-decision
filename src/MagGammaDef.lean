import Mathlib.GroupTheory.Nilpotent

/-!
La série centrale descendante commence au degré un. Le degré zéro
supplémentaire est aussi le groupe entier.
-/

namespace XG.MW
open scoped commutatorElement

abbrev gamma (G : Type) [Group G] (i : ℕ) : Subgroup G :=
  (⊤ : Subgroup G).lowerCentralSeries (i-1)

end XG.MW

