import Lattices
import Witness
import CostMatrixDef

/-! Sums of answers in an arbitrary nontrivial cyclic group. The modulus
is a parameter of the instance, rather than a parameter of the search. -/
namespace XG.Cyclic

abbrev Targets (m r : ℕ) := Fin m → ZMod r
abbrev Mark (k d r : ℕ) := (Fin k → Fin d) → Option (ZMod r)

variable {k m n r d : ℕ}

def score (t : Targets m r) : FreeGroup (Fin m) →* Multiplicative (ZMod r) :=
  FreeGroup.lift fun e => Multiplicative.ofAdd (t e)

def Valid (q : Table k m n) (t : Targets m r) : Prop :=
  ∀ w, exactWord q w → score t w = 1

def Truncated (q : Table k m n) (t : Targets m r) (s : ℕ) : Prop :=
  ∀ w, deepWord q s w → score t w = 1

def LatticeTest (q : Table k m n) (t : Targets m r) (s : ℕ) : Prop :=
  ∀ z ∈ lattice (deepWord q s), ∑ e, z e • t e = 0

def Period (r : ℕ) (s : Switch k n d) : Prop := ∀ i x a, (s i x)^[r] a = a

def Marked (q : Table k m n) (t : Targets m r) (s : Switch k n d) (c : Mark k d r) : Prop :=
  (∃ x, c x ≠ none) ∧ ∀ e x, c (fun i => s i (q i e) (x i)) =
    (c x).map (fun b => t e + b)

def Witness (q : Table k m n) (t : Targets m r) (d : ℕ) : Prop :=
  0 < d ∧ ∃ s : Switch k n d, Period r s ∧ ∃ c : Mark k d r, Marked q t s c

theorem truncated_iff (q : Table k m n) (t : Targets m r) {s : ℕ}
    (h : LiftAt q s 2) : Truncated q t s ↔ Valid q t := by
  constructor
  · intro ht w hw
    exact ht w (exact_deep q s hw)
  · intro hv w hw
    obtain ⟨z,hz,he⟩ := h.preserve q (score t) hw
    exact he.symm.trans (hv z hz)

open RatPoly

def labels (k s : ℕ) (t : Targets m r) (u : Ind k m s) : ZMod r :=
  (((cols k m s).get u).map t).sum

def Test (q : Table k m n) (t : Targets m r) (s : ℕ) : Prop :=
  ∀ x : Ind k m s → ℤ, (∀ i, ∑ j, x j * gram q s j i = 0) →
    (∑ j, (x j : ZMod r) * labels k s t j) = 0

def ModTest (q : Table k m n) (t : Targets m r) (s : ℕ) : Prop :=
  ∀ x : Ind k m s → ZMod (r ^ budget k m s),
    (∀ i, ∑ j, x j * (gram q s j i : ZMod (r ^ budget k m s)) = 0) →
      (∑ j, ((x j).val : ZMod r) * labels k s t j) = 0

end XG.Cyclic
