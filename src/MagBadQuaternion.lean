import MagBadDeep
import Mathlib.Data.ZMod.Basic

/-!
Le détecteur se construit dans les permutations des huit quaternions
unités ±1, ±i, ±j, ±k. Les identités de permutations sont vérifiées sur
chacun des huit éléments. La permutation qui change le signe commute
avec tous les éléments de l'image du libre.
-/

namespace XG.MW.Bad
noncomputable section
open scoped commutatorElement

inductive Eight
  | one | mone | i | mi | j | mj | k | mk

namespace Eight

def flip : Eight → Eight
  | one => mone
  | mone => one
  | i => mi
  | mi => i
  | j => mj
  | mj => j
  | k => mk
  | mk => k

def leftI : Eight → Eight
  | one => i
  | mone => mi
  | i => mone
  | mi => one
  | j => k
  | mj => mk
  | k => mj
  | mk => j

def leftJ : Eight → Eight
  | one => j
  | mone => mj
  | i => mk
  | mi => k
  | j => mone
  | mj => one
  | k => i
  | mk => mi

def rotate : Eight → Eight
  | one => one
  | mone => mone
  | i => j
  | mi => mj
  | j => k
  | mj => mk
  | k => i
  | mk => mi

end Eight

abbrev L := Equiv.Perm Eight

def Z : L :=
  ⟨Eight.flip, Eight.flip, by intro a; cases a <;> rfl, by intro a; cases a <;> rfl⟩

def I : L :=
  ⟨Eight.leftI, Eight.flip ∘ Eight.leftI,
    by intro a; cases a <;> rfl, by intro a; cases a <;> rfl⟩

def J : L :=
  ⟨Eight.leftJ, Eight.flip ∘ Eight.leftJ,
    by intro a; cases a <;> rfl, by intro a; cases a <;> rfl⟩

def K : L := I * J

def S : L :=
  ⟨Eight.rotate, Eight.rotate ∘ Eight.rotate,
    by intro a; cases a <;> rfl, by intro a; cases a <;> rfl⟩

theorem flip_ne : Z ≠ 1 := by
  intro h
  have e : Eight.mone = Eight.one := DFunLike.congr_fun h Eight.one
  contradiction

theorem flip_sq : Z * Z = 1 := by
  apply Equiv.Perm.ext
  intro a
  cases a <;> rfl

theorem comm_ij : ⁅I,J⁆ = Z := by
  apply Equiv.Perm.ext
  intro a
  cases a <;> rfl

theorem comm_si : ⁅S,I⁆ = K := by
  apply Equiv.Perm.ext
  intro a
  cases a <;> rfl

theorem comm_sk : ⁅S,K⁆ = J := by
  apply Equiv.Perm.ext
  intro a
  cases a <;> rfl

theorem comm_sj : ⁅S,J⁆ = I := by
  apply Equiv.Perm.ext
  intro a
  cases a <;> rfl

def images : Fin 3 → L
  | 0 => I
  | 1 => J
  | 2 => S

def phi : F →* L := FreeGroup.lift images

theorem phi_x : phi x = I := FreeGroup.lift_apply_of
theorem phi_y : phi y = J := FreeGroup.lift_apply_of
theorem phi_s : phi s = S := FreeGroup.lift_apply_of

theorem phi_r₁ : phi r₁ = Z := by
  unfold r₁
  rw [map_commutatorElement, phi_x, phi_y, comm_ij]

theorem phi_r₂ : phi r₂ = 1 := by
  unfold r₂
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, phi_x, phi_y, phi_s]
  apply Equiv.Perm.ext
  intro a
  cases a <;> rfl

theorem phi_r₃ : phi r₃ = 1 := by
  unfold r₃
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, phi_x, phi_y, phi_s]
  apply Equiv.Perm.ext
  intro a
  cases a <;> rfl

theorem flip_commutes (g : F) : Commute Z (phi g) := by
  induction g using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_right _
  | of b =>
    rw [phi, FreeGroup.lift_apply_of]
    apply Equiv.Perm.ext
    intro a
    fin_cases b <;> cases a <;> rfl
  | inv_of b ih => rw [map_inv]; exact ih.inv_right
  | mul g h hg hh => rw [map_mul]; exact hg.mul_right hh

theorem phi_period (m : ℕ) : phi (u (3*m)) = I := by
  induction m with
  | zero => exact phi_x
  | succ m ih =>
    rw [Nat.mul_succ, u, u, u, map_commutatorElement, map_commutatorElement,
      map_commutatorElement, phi_s, ih, comm_si, comm_sk, comm_sj]

theorem phi_w (m : ℕ) : phi (w m) = Z := by
  rw [w, map_commutatorElement, phi_period, phi_y, comm_ij]

end
end XG.MW.Bad

