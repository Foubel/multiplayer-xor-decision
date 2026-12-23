import Words
import Mathlib.Data.List.Sublists

/-! A single square matrix indexed by short positive words on the clauses.
An entry compares subsequences directly. The alphabet of questions is
never enumerated. Multiplicities count choices of positions. -/
namespace XG.RatPoly
variable {k m n : ℕ}

def words (m : ℕ) : ℕ → List (List (Fin m))
 | 0 => [[]]
 | d+1 => [] :: (List.finRange m).flatMap (fun i => (words m d).map (i :: ·))

def colDepth (k s : ℕ) : ℕ := k*s+1
def cols (k m s : ℕ) := words m (colDepth k s)
abbrev Ind (k m s : ℕ) := Fin (cols k m s).length

def short {X : Type} (s : ℕ) (l : List X) : List (List X) :=
  l.sublists'.filter (fun u => decide (u.length ≤ s))

def common {X : Type} [DecidableEq X] (s : ℕ) (x y : List X) : ℕ :=
  ((short s x).map (fun u => (short s y).count u)).sum

def weight (q : Table k m n) (s : ℕ) (x y : List (Fin m)) : ℕ :=
  ∏ i : Fin k, common s (x.map (q i)) (y.map (q i))

def gram (q : Table k m n) (s : ℕ) (u v : Ind k m s) : ℤ :=
  (weight q s ((cols k m s).get u) ((cols k m s).get v) : ℤ)

def labels (k s : ℕ) (t : Targets m) (u : Ind k m s) : ZMod 2 :=
  (((cols k m s).get u).map t).sum

def bits (k s : ℕ) := (colDepth k s + colDepth k s) * k

def budget (k m s : ℕ) := ((m+1)^colDepth k s + 2)^2 * (bits k s + 1)

def Test (q : Table k m n) (t : Targets m) (s : ℕ) : Prop :=
  ∀ x : Ind k m s → ℤ, (∀ i, ∑ j, x j * gram q s j i = 0) →
    (∑ j, (x j : ZMod 2) * labels k s t j) = 0

def ModTest (q : Table k m n) (t : Targets m) (s : ℕ) : Prop :=
  ∀ x : Ind k m s → ZMod (2 ^ budget k m s),
    (∀ i, ∑ j, x j * (gram q s j i : ZMod (2 ^ budget k m s)) = 0) →
      (∑ j, ((x j).val : ZMod 2) * labels k s t j) = 0

end XG.RatPoly
