import CostMatrixDef

/-! Patterns used to factor the Gram matrix. Only the Gram entries,
not the full space of patterns, are needed by the algorithm. -/
namespace XG.RatPoly
variable {k m n : ℕ}

abbrev Pattern (n s : ℕ) := {u : List (Fin n) // u.length ≤ s}

def feature (q : Table k m n) (s : ℕ) (u : Fin k → Pattern n s)
    (v : List (Fin m)) : ℤ :=
  ∏ i : Fin k, (((v.map (q i)).sublists'.count (u i).val) : ℤ)

def Fits (q : Table k m n) (s : ℕ) (x : Ind k m s → ℤ) : Prop :=
  ∀ u : Fin k → Pattern n s,
    ∑ j, x j * feature q s u ((cols k m s).get j) = 0

def pos {X : Type} (v : List X) : FreeGroup X :=
  (v.map FreeGroup.of).prod

end XG.RatPoly
