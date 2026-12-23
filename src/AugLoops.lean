import AugMu

/-!
Le noyau du bord des arêtes est l'image des lacets. Le choix de
représentants sert au calcul dans un degré fixé, sans naturalité exigée.
-/

namespace XG.Aug.Fox
noncomputable section

variable {F Q : Type} [Group F] [Group Q] (π : F →* Q)

structure Reps where
  rep : Q → F
  proj : ∀ q, π (rep q) = q
  one : rep 1 = 1

def chooseReps (hπ : Function.Surjective π) : Reps π := by
  classical
  choose v hv using hπ
  exact
    { rep := fun q => if q = 1 then 1 else v q
      proj := fun q => by split <;> simp_all
      one := by simp }

def loops : AddSubgroup (Full π) where
  carrier := {u | ∃ x, π x = 1 ∧ path π x = u}
  zero_mem' := ⟨1, map_one π, path_one π⟩
  add_mem' := by
    rintro u v ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x*y, by rw [map_mul, hx, hy, mul_one], loop_mul π hx y⟩
  neg_mem' := by
    rintro u ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, by rw [map_inv, hx, inv_one], loop_inv π hx⟩

namespace Reps

variable {π} (s : Reps π)

def loop (q : Q) (g : F) : F := s.rep q * g * (s.rep (q * π g))⁻¹

@[simp] theorem loop_proj (q : Q) (g : F) : π (s.loop q g) = 1 := by
  rw [loop, map_mul, map_mul, map_inv, s.proj, s.proj, mul_inv_cancel]

@[simp] theorem loop_one (q : Q) : s.loop q 1 = 1 := by
  rw [loop, map_one, mul_one, mul_one, mul_inv_cancel]

theorem loop_mul (q : Q) (g h : F) :
    s.loop q (g*h) = s.loop q g * s.loop (q * π g) h := by
  simp only [loop, map_mul, mul_assoc, inv_mul_cancel_left]

theorem loop_base {x : F} (hx : π x = 1) : s.loop 1 x = x := by
  rw [loop, hx, mul_one, s.one, one_mul, inv_one, mul_one]

theorem path_loop (q : Q) (g : F) :
    path π (s.loop q g) =
      symbol π q g - (path π (s.rep (q*π g)) - path π (s.rep q)) := by
  have he := Fox.loop_mul π (s.loop_proj q g) (s.rep (q*π g))
  have hl : s.loop q g * s.rep (q * π g) = s.rep q * g := by
    rw [loop, inv_mul_cancel_right]
  rw [hl, path_mul, s.proj] at he
  rw [eq_sub_of_add_eq he.symm]
  abel

theorem path_reduce (w : Full π) :
    w - extend (fun q => path π (s.rep q)) (mu π w) ∈ loops π := by
  induction w using sym_induction π with
  | zero => rw [map_zero, map_zero, sub_zero]; exact (loops π).zero_mem
  | base q g =>
    rw [mu_symbol, map_sub, extend_atom, extend_atom, ← s.path_loop]
    exact ⟨_, s.loop_proj q g, rfl⟩
  | add z w hz hw =>
    rw [map_add, map_add, add_sub_add_comm]
    exact (loops π).add_mem hz hw
  | smul a z hz =>
    rw [map_smul, map_smul, ← smul_sub]
    exact (loops π).zsmul_mem hz a

end Reps

theorem kernel_path (hπ : Function.Surjective π) {w : Full π} (hw : mu π w = 0) :
    ∃ x, π x = 1 ∧ path π x = w := by
  have h := (chooseReps π hπ).path_reduce w
  rw [hw, map_zero, sub_zero] at h
  exact h

theorem path_kernel_iff (hπ : Function.Surjective π) (w : Full π) :
    mu π w = 0 ↔ ∃ x, π x = 1 ∧ path π x = w := by
  refine ⟨kernel_path π hπ, ?_⟩
  rintro ⟨x, hx, rfl⟩
  rw [mu_path, hx, diff_one]

end
end XG.Aug.Fox
