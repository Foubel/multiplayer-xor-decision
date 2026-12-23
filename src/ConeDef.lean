import Defaut

/-! Interface des cônes multiplicatifs. La tour commence en profondeur 2.
    Les dimensions des cycles de `KillAb n` sont `n+1`. -/
namespace XG

def coneA (n h : ℕ) : ℕ := 1 + (n+1) * (h-1)

theorem coneA_ge (n h : ℕ) : h ≤ coneA n h := by
  unfold coneA
  rw [Nat.succ_mul]
  omega

/-- Profondeur du domaine commun des cônes, le composé q₀ ∘ ⋯ ∘ qₙ₋₁. -/
def coneP : ℕ → ℕ → ℕ
  | 0, h => h
  | n+1, h => coneP n (if n = 0 then h else coneA n (coneP n h))

/-- Perte du passage des chaînes abéliennes aux remplissages de Moore. -/
def coneQ (n h : ℕ) : ℕ := if n = 0 then h else coneA n (coneP n h)

@[simp] theorem coneQ_zero (h : ℕ) : coneQ 0 h = h := rfl
@[simp] theorem coneP_zero (h : ℕ) : coneP 0 h = h := rfl
theorem coneQ_succ (n h : ℕ) : coneQ (n+1) h = coneA (n+1) (coneP (n+1) h) := rfl
theorem coneP_succ (n h : ℕ) : coneP (n+1) h = coneP n (coneQ n h) := rfl

theorem coneP_ge (n h : ℕ) : h ≤ coneP n h := by
  induction n generalizing h with
  | zero => exact Nat.le_refl h
  | succ n ih =>
    rw [coneP_succ]
    refine Nat.le_trans ?_ (ih _)
    cases n with
    | zero => exact Nat.le_refl h
    | succ n => exact Nat.le_trans (ih h) (coneA_ge _ _)

theorem coneQ_ge (n h : ℕ) : h ≤ coneQ n h := by
  cases n with
  | zero => exact Nat.le_refl h
  | succ n => exact Nat.le_trans (coneP_ge _ _) (coneA_ge _ _)

structure SimpOps (B : ℕ → Type) [∀ n, Group (B n)] extends ConeStep.Ops B where
  dd : ∀ n i j, i ≤ j → j ≤ n+1 → ∀ u,
      d n i (d (n+1) (j+1) u) = d n j (d (n+1) i u)

variable {B : ℕ → Type} [∀ n, Group (B n)]

/-- Forme duale de (C1). La loi de `P` est écrite multiplicativement. -/
def SimpOps.KillAb (F : SimpOps B) (n : ℕ) (D : B (n+1) → Prop) : Prop :=
  ∀ (P : Type) [CommGroup P] (f : B (n+1) →* P),
    (∀ y : B (n+2), ConeStep.alt (fun i => f (F.d (n+1) i y)) (n+2) = 1) →
    ∀ x : B (n+1), D x → (∀ i, i ≤ n+1 → F.d n i x = 1) → f x = 1

end XG
