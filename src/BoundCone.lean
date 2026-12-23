import ConeDef
import Mathlib.Computability.Primrec.Basic

/-!
Le changement de variable h ↦ h−1 transforme la récurrence emboîtée
des profondeurs en une récurrence ordinaire de coefficients entiers.
Le calcul est valable même en profondeur zéro.
-/

namespace XG

/-- Coefficient du domaine commun des cônes après décalage. -/
def coneSlope : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * coneSlope n * coneSlope n

theorem coneP_sub_one (n h : ℕ) : coneP n h - 1 = coneSlope n * (h-1) := by
  induction n generalizing h with
  | zero => simp [coneSlope]
  | succ n ih =>
    rw [coneP_succ, ih, coneSlope]
    cases n with
    | zero => simp [coneSlope]
    | succ n =>
      rw [coneQ_succ, coneA, Nat.add_sub_cancel_left, ih]
      ac_rfl

theorem coneQ_affine (n h : ℕ) :
    coneQ n h = if n = 0 then h else 1 + (n+1) * (coneSlope n * (h-1)) := by
  rw [coneQ, coneA, coneP_sub_one]

theorem coneP_affine (n h : ℕ) :
    coneP n h = if n ≤ 1 then h else 1 + coneSlope n * (h-1) := by
  by_cases hn : n ≤ 1
  · rw [ite_eq_left hn]
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · rfl
    · rfl
  · rw [ite_eq_right hn, ← coneP_sub_one]
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 := ⟨n-2, by omega⟩
    have e := coneP_ge (i+1) (coneQ (i+1) h)
    rw [coneQ_succ, coneA] at e
    rw [coneP_succ, coneQ_succ, coneA]
    omega

open Primrec

theorem primrec_coneSlope : Primrec coneSlope := by
  have p : Primrec₂ (fun n y : ℕ => (n+1) * y * y) :=
    nat_mul.comp₂ (nat_mul.comp₂ (succ.comp₂ .left) .right) .right
  apply (nat_rec₁ 1 p).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n+1) * _ * _ = _
    rw [ih, coneSlope]

theorem primrec_coneP : Primrec₂ coneP := by
  have p : Primrec₂ (fun n h : ℕ => if n ≤ 1 then h else 1 + coneSlope n * (h-1)) :=
    Primrec₂.mk <| Primrec.ite (nat_le.comp fst (.const 1)) snd
      (nat_add.comp (.const 1) (nat_mul.comp (primrec_coneSlope.comp fst)
        (nat_sub.comp snd (.const 1))))
  exact p.of_eq fun n h => (coneP_affine n h).symm

theorem primrec_coneQ : Primrec₂ coneQ := by
  have p : Primrec₂ (fun n h : ℕ =>
      if n = 0 then h else 1 + (n+1) * (coneSlope n * (h-1))) :=
    Primrec₂.mk <| Primrec.ite (Primrec.eq.comp fst (.const 0)) snd
      (nat_add.comp (.const 1) (nat_mul.comp (succ.comp fst)
        (nat_mul.comp (primrec_coneSlope.comp fst) (nat_sub.comp snd (.const 1)))))
  exact p.of_eq fun n h => (coneQ_affine n h).symm

end XG

