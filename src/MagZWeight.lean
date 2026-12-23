import MagDef

/-!
Le coefficient linéaire d'une lettre de poids inférieur au degré
s'annule. Le calcul se fait dans l'algèbre de groupe intégrale elle-même,
en testant une fonction additive par ses différences d'ordre deux.
-/

namespace XG.MW.Rewriter
noncomputable section
open XG.Aug RightDiff

variable {X : Type} (a : X)

open Classical in
def countHom : FreeGroup X →* Multiplicative ℤ :=
  FreeGroup.lift fun b => Multiplicative.ofAdd (if b = a then 1 else 0)

def count (z : FreeGroup X) : ℤ := (countHom a z).toAdd

@[simp] theorem count_one : count a 1 = 0 := by simp [count]

@[simp] theorem count_mul (g h : FreeGroup X) :
    count a (g*h) = count a g + count a h := by simp [count]

@[simp] theorem count_inv (g : FreeGroup X) : count a g⁻¹ = -(count a g) := by
  simp [count]

@[simp] theorem count_self : count a (FreeGroup.of a) = 1 := by
  simp [count, countHom]

theorem count_other {b : X} (h : b ≠ a) : count a (FreeGroup.of b) = 0 := by
  simp [count, countHom, h]

theorem count_diff (z : FreeGroup X) : extend (count a) (diff z) = count a z := by
  rw [Aug.diff_eq, ← atom_one, map_sub, extend_atom, extend_atom, count_one, sub_zero]

theorem linear_zero {z : ZR (FreeGroup X)} (hz : z ∈ fil (FreeGroup X) 2) :
    extend (count a) z = 0 := by
  have v : Van 2 (count a) := by
    rw [Van]
    intro x
    rw [Van]
    intro y
    funext g
    simp [D]
  exact (van_iff _ _).mp v _ hz

variable {a} {z : ZR (FreeGroup X)}

theorem left_zero (h : z ∈ fil (FreeGroup X) 1) (hz : extend (count a) z = 0)
    (u : ZR (FreeGroup X)) : extend (count a) (u*z) = 0 := by
  induction u using atom_induction with
  | zero => simp
  | add s t hs ht => rw [add_mul, map_add, hs, ht, add_zero]
  | smul n s hs => rw [smul_mul_assoc, map_smul, hs, smul_zero]
  | basis g =>
    have e := linear_zero a (fil_mul (diff_mem_fil g) h)
    rwa [Aug.diff_eq, sub_mul, one_mul, map_sub, hz, sub_zero] at e

theorem right_zero (h : z ∈ fil (FreeGroup X) 1) (hz : extend (count a) z = 0)
    (u : ZR (FreeGroup X)) : extend (count a) (z*u) = 0 := by
  induction u using atom_induction with
  | zero => simp
  | add s t hs ht => rw [mul_add, map_add, hs, ht, add_zero]
  | smul n s hs => rw [mul_smul_comm, map_smul, hs, smul_zero]
  | basis g =>
    have e := linear_zero a (fil_mul h (diff_mem_fil g))
    rwa [Aug.diff_eq, mul_sub, mul_one, map_sub, hz, sub_zero] at e

variable (a) {w : X → ℕ} {n : ℕ}

theorem weighted (h : W w n z) :
    (0 < n → z ∈ fil (FreeGroup X) 1) ∧
    (w a < n → extend (count a) z = 0) := by
  induction h with
  | base => exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  | letter b =>
    refine ⟨fun _ => diff_mem_fil _, fun h => ?_⟩
    rw [count_diff]
    exact count_other _ (fun e => by subst b; exact (lt_irrefl _ h))
  | zero => exact ⟨fun _ => Submodule.zero_mem _, fun _ => map_zero _⟩
  | add _ _ h₁ h₂ =>
    exact ⟨fun h => Submodule.add_mem _ (h₁.1 h) (h₂.1 h),
      fun h => by rw [map_add, h₁.2 h, h₂.2 h, add_zero]⟩
  | smul c _ ih =>
    exact ⟨fun h => Submodule.smul_mem _ c (ih.1 h),
      fun h => by rw [map_smul, ih.2 h, smul_zero]⟩
  | @mul i j x y _ _ h₁ h₂ =>
    constructor
    · intro h
      by_cases hi : 0 < i
      · exact fil_right (h₁.1 hi) _
      · exact fil_left _ (h₂.1 (by omega))
    · intro h
      by_cases hi : 0 < i
      · by_cases hj : 0 < j
        · exact linear_zero a (fil_mul (h₁.1 hi) (h₂.1 hj))
        · exact right_zero (h₁.1 hi) (h₁.2 (by omega)) y
      · exact left_zero (h₂.1 (by omega)) (h₂.2 (by omega)) x
  | lower e _ ih =>
    exact ⟨fun h => ih.1 (h.trans_le e), fun h => ih.2 (h.trans_le e)⟩

theorem count_eq_zero {g : FreeGroup X} (ha : w a < n) (h : W w n (diff g)) :
    count a g = 0 :=
  (count_diff a g).symm.trans ((weighted a h).2 ha)

end
end XG.MW.Rewriter

