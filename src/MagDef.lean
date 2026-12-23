import AugFil

/-! Weighted (integral, noncompleted) augmentation filtration and elimination. -/
namespace XG.MW
noncomputable section
open XG.Aug
variable {X : Type}

/-- Elements of degree at least n in the weighted group ring. -/
inductive W (w : X → ℕ) : ℕ → ZR (FreeGroup X) → Prop
 | base (z) : W w 0 z
 | letter (x : X) : W w (w x) (diff (FreeGroup.of x))
 | zero (n : ℕ) : W w n 0
 | add {n x y} : W w n x → W w n y → W w n (x+y)
 | smul {n x} (c : ℤ) : W w n x → W w n (c • x)
 | mul {i j x y} : W w i x → W w j y → W w (i+j) (x*y)
 | lower {i j x} : i ≤ j → W w j x → W w i x

abbrev Y (a : X) := {b : X // b ≠ a} × ℕ
def next (w : X → ℕ) (a : X) (p : Y a) : ℕ := w p.1 + p.2 * w a

def it (a b : X) : ℕ → FreeGroup X
 | 0 => FreeGroup.of b
 | n+1 => FreeGroup.of a * it a b n * (FreeGroup.of a)⁻¹ * (it a b n)⁻¹

def beta (a : X) : FreeGroup (Y a) →* FreeGroup X :=
  FreeGroup.lift fun p => it a p.1 p.2

def Reflects : Prop :=
  ∀ {X : Type} (w : X → ℕ) (_ : ∀ x, 0 < w x) (a : X)
    (N : ℕ) (v : FreeGroup (Y a)),
    W w N (diff (beta a v)) → W (next w a) N (diff v)

def Rewrite : Prop :=
  ∀ {X : Type} (w : X → ℕ) (_ : ∀ x, 0 < w x) (a : X)
    (N : ℕ) (_ : w a < N) (z : FreeGroup X),
    W w N (diff z) → ∃ j : ℕ, ∃ v : FreeGroup (Y a),
      FreeGroup.of a ^ j * z * (FreeGroup.of a ^ j)⁻¹ = beta a v

end
end XG.MW
