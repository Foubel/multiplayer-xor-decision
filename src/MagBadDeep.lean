import MagBadSubgroup

/-!
Le mot uₙ est un commutateur avec s itéré n fois. Son image dans le
quotient par les trois relations commute toujours avec celles de x et y.
Les profondeurs sont calculées dans la série centrale du groupe ambiant.
-/

namespace XG.MW.Bad
noncomputable section
open scoped commutatorElement

def u : ℕ → F
  | 0 => x
  | n+1 => ⁅s, u n⁆

def w (m : ℕ) := ⁅u (3*m), y⁆

theorem rho_comm : Commute (rho x) (rho y) := by
  have h := rho_r₁
  unfold r₁ at h
  rwa [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h

def turn : Q →* Q := (MulAut.conj (rho s)).toMonoidHom

theorem turn_x : turn (rho x) = rho y := by
  have h := rho_r₂
  unfold r₂ at h
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h
  exact h

theorem turn_y : turn (rho y) = rho x * rho y := by
  have h := rho_r₃
  unfold r₃ at h
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_mul, mul_inv_eq_one] at h
  exact h

theorem rho_u (n : ℕ) : Commute (rho (u n)) (rho x) ∧ Commute (rho (u n)) (rho y) := by
  induction n with
  | zero => exact ⟨Commute.refl _, rho_comm⟩
  | succ n ih =>
    have hy := ih.1.map turn
    have hxy := ih.2.map turn
    rw [turn_x] at hy
    rw [turn_y] at hxy
    have hx : Commute (turn (rho (u n))) (rho x) := by
      simpa only [mul_inv_cancel_right] using hxy.mul_right hy.inv_right
    have e : rho (u (n+1)) = turn (rho (u n)) * (rho (u n))⁻¹ := by
      rw [u, map_commutatorElement]
      rfl
    rw [e]
    exact ⟨hx.mul_left ih.1.inv_left, hy.mul_left ih.2.inv_left⟩

theorem w_mem (m : ℕ) : (w m,1) ∈ H := by
  rw [mem_iff, map_one, w, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact (rho_u _).2

theorem u_gamma (n : ℕ) : u n ∈ gamma F (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [u, show n+1+1 = 1+(n+1) by omega]
    exact gamma_comm (i := 1) (j := n+1) (by decide) (by omega)
      (show s ∈ gamma F 1 by simp) ih

theorem w_gamma (m : ℕ) : w m ∈ gamma F (3*m+2) :=
  gamma_comm (i := 3*m+1) (j := 1) (by omega) (by decide)
    (u_gamma (3*m)) (show y ∈ gamma F 1 by simp)

theorem ambient_gamma (m : ℕ) : (w m,1) ∈ gamma Ambient (3*m+2) :=
  gamma_map (MonoidHom.inl F F) (w_gamma m)

end
end XG.MW.Bad

