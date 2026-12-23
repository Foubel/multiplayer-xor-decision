import CostBounds
import CostRAMResidue

/-!
Interface du calcul des entrées en mémoire. Les questions sont lues par
indice de joueur et de clause. Les colonnes de la matrice sont les variables
et ses lignes sont les équations, comme dans la définition de `ModTest`.
-/
namespace XG.RatPoly.Build
open Bits

def cap (k s : ℕ) : ℕ :=
  k + s + 2^(colDepth k s + colDepth k s) + bits k s + 1

variable {ι : Type} {k m n : ℕ}

def encQ (q : Table k m n) : D :=
  D.a (List.ofFn fun i : Fin k => D.a (List.ofFn fun e : Fin m => D.n (q i e).val))

def encG (q : Table k m n) (s : ℕ) : D :=
  D.a (List.ofFn fun i => D.a (List.ofFn fun j => D.n (gram q s j i).natAbs))

structure Params (g : Env ι) (k s : ℕ) (m : ι → ℕ) where
  hsize : ∀ i, (m i + 1)^colDepth k s ≤ g.w i
  hcap : ∀ i, cap k s ≤ g.w i
  cm : C g (fun i => D.n (m i))

end XG.RatPoly.Build
