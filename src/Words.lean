import DepthDef
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

/-! Specifications, not postulates. The table is an explicit total array and the
weights are arbitrary positive reals. Labels (including unused ones) are local.
This adapts exponents, exactWord, outcomes and commutingValue from Xor4. -/
namespace XG

abbrev Table (k m n : ℕ) := Fin k → Fin m → Fin n
abbrev Targets (m : ℕ) := Fin m → ZMod 2
abbrev Algorithm := ∀ {k m n : ℕ}, Table k m n → Targets m → Bool
variable {k m n : ℕ}

noncomputable section

def exponents (E : Type) [DecidableEq E] : FreeGroup E →* Multiplicative (E → ℤ) :=
  FreeGroup.lift fun e => Multiplicative.ofAdd (fun x => if x = e then (1:ℤ) else 0)

def exactWord (q : Table k m n) (w : FreeGroup (Fin m)) : Prop :=
  ∀ i, FreeGroup.map (q i) w = 1

def deepWord (q : Table k m n) (s : ℕ) (w : FreeGroup (Fin m)) : Prop :=
  ∀ i, deep s (FreeGroup.map (q i) w)

def lattice (P : FreeGroup (Fin m) → Prop) : Set (Fin m → ℤ) :=
  {z | ∃ w, P w ∧ (exponents _ w).toAdd = z}

/-- Uniform strengthening with all output depths at least two. -/
def Lifts (N : ℕ → ℕ → ℕ) : Prop :=
  (∀ k t, 2 ≤ t → t ≤ N k t) ∧
  ∀ {k m n} (q : Table k m n) (t : ℕ), 2 ≤ t → ∀ w, deepWord q (N k t) w →
    ∃ v, deep t v ∧ ∀ i, FreeGroup.map (q i) v = FreeGroup.map (q i) w

def LatticeEquality (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ {k m n} (q : Table k m n), lattice (exactWord q) = lattice (deepWord q (N k 2))


end

def score (t : Targets m) : FreeGroup (Fin m) →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun e => Multiplicative.ofAdd (t e)

def Valid (q : Table k m n) (t : Targets m) : Prop :=
  ∀ w, exactWord q w → score t w = 1

def Truncated (q : Table k m n) (t : Targets m) (s : ℕ) : Prop :=
  ∀ w, deepWord q s w → score t w = 1

end XG
