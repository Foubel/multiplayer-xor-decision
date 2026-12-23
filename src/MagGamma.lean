import MagGammaDef
import Relative

/-!
Les commutateurs ajoutent les degrés de la série centrale descendante.
Le lemme des trois sous-groupes est appliqué dans un quotient.
L'inclusion dans les groupes de dimension vaut pour tout groupe.
-/

namespace XG.MW
open scoped commutatorElement

variable {G H : Type} [Group G] [Group H]

@[simp] theorem gamma_zero (G : Type) [Group G] : gamma G 0 = ⊤ := rfl
@[simp] theorem gamma_one (G : Type) [Group G] : gamma G 1 = ⊤ := rfl

theorem gamma_anti {m n : ℕ} (h : m ≤ n) : gamma G n ≤ gamma G m :=
  Subgroup.lowerCentralSeries_antitone ⊤ (Nat.sub_le_sub_right h 1)

theorem gamma_map (f : G →* H) {n : ℕ} {x : G} (hx : x ∈ gamma G n) :
    f x ∈ gamma H n := by
  have h : (gamma G n).map f ≤ gamma H n := by
    unfold gamma
    rw [Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono _ le_top
  exact h (Subgroup.mem_map_of_mem f hx)

/-- Rotation modulo un sous-groupe normal. -/
theorem rotate {A B C D : Subgroup G} [D.Normal]
    (h₁ : ⁅⁅B,C⁆,A⁆ ≤ D) (h₂ : ⁅⁅C,A⁆,B⁆ ≤ D) : ⁅⁅A,B⁆,C⁆ ≤ D := by
  rw [← QuotientGroup.ker_mk' D, ← Subgroup.map_eq_bot_iff,
    Subgroup.map_commutator, Subgroup.map_commutator] at h₁ h₂ ⊢
  exact Subgroup.commutator_commutator_eq_bot_of_rotate h₁ h₂

private theorem comm_lower (a b : ℕ) :
    ⁅(⊤ : Subgroup G).lowerCentralSeries a, (⊤ : Subgroup G).lowerCentralSeries b⁆ ≤
      (⊤ : Subgroup G).lowerCentralSeries (a+b+1) := by
  induction a generalizing b with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero, Subgroup.commutator_comm, Nat.zero_add]
    exact le_rfl
  | succ a ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    apply rotate
    · rw [Subgroup.commutator_comm (⊤ : Subgroup G), ← Subgroup.lowerCentralSeries_succ,
        Subgroup.commutator_comm, show a+1+b+1 = a+(b+1)+1 by omega]
      exact ih (b+1)
    · rw [Subgroup.commutator_comm ((⊤ : Subgroup G).lowerCentralSeries b),
        show a+1+b+1 = a+b+1+1 by omega]
      exact Subgroup.commutator_mono_left (ih b)

theorem gamma_comm_le {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    ⁅gamma G i, gamma G j⁆ ≤ gamma G (i+j) := by
  unfold gamma
  rw [show i+j-1 = (i-1)+(j-1)+1 by omega]
  exact comm_lower _ _

theorem gamma_comm {i j : ℕ} (hi : 0 < i) (hj : 0 < j) {x y : G}
    (hx : x ∈ gamma G i) (hy : y ∈ gamma G j) :
    x*y*x⁻¹*y⁻¹ ∈ gamma G (i+j) :=
  gamma_comm_le hi hj (Subgroup.commutator_mem_commutator hx hy)

theorem gamma_le_delta (G : Type) [Group G] (n : ℕ) : gamma G n ≤ XG.delta G n := by
  cases n with
  | zero => intro x _; rw [mem_delta, fil_zero]; exact Submodule.mem_top
  | succ n =>
    induction n with
    | zero => exact fun x _ => Aug.diff_mem_fil x
    | succ n ih =>
      change ⁅gamma G (n+1), (⊤ : Subgroup G)⁆ ≤ _
      rw [Subgroup.commutator_comm]
      exact Subgroup.commutator_le.mpr (fun p _ _ hx => Col.bracket_delta p (ih hx))

end XG.MW

