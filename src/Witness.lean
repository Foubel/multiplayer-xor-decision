import Words
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators

/-! Two families of positive certificates. Only the small combinatorial
certificate (involutions and partial signs) is searched by the decision program. -/
namespace XG

variable {k m n d : ℕ}

def Detected (q : Table k m n) (t : Targets m) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : FreeGroup (Fin n) →* G),
    ∀ w, (∀ i, f (FreeGroup.map (q i) w) = 1) → score t w = 1

abbrev Switch (k n d : ℕ) := Fin k → Fin n → Fin d → Fin d
abbrev Mark (k d : ℕ) := (Fin k → Fin d) → Option (ZMod 2)

def Invol (s : Switch k n d) : Prop := ∀ i x a, s i x (s i x a) = a

def Marked (q : Table k m n) (t : Targets m) (s : Switch k n d) (c : Mark k d) : Prop :=
  (∃ x, c x ≠ none) ∧ ∀ e x, c (fun i => s i (q i e) (x i)) =
    (c x).map (fun b => t e + b)

def Witness (q : Table k m n) (t : Targets m) (d : ℕ) : Prop :=
  0 < d ∧ ∃ s : Switch k n d, Invol s ∧ ∃ c : Mark k d, Marked q t s c

instance (s : Switch k n d) : Decidable (Invol s) := by
  unfold Invol
  infer_instance

instance (q : Table k m n) (t : Targets m) (s : Switch k n d) (c : Mark k d) :
    Decidable (Marked q t s c) := by
  unfold Marked
  infer_instance

instance (q : Table k m n) (t : Targets m) (d : ℕ) : Decidable (Witness q t d) := by
  unfold Witness
  infer_instance

end XG
