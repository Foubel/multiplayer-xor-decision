import MagGamma
import Mathlib.Tactic.FinCases

/-!
Le sous-groupe fixe du contre-exemple est donné par six couples de
mots sur trois lettres. On l'identifie au produit fibré sur le quotient
par les trois relations, et on vérifie ses deux projections.
-/

namespace XG.MW.Bad
noncomputable section
open scoped commutatorElement

abbrev F := FreeGroup (Fin 3)
abbrev Ambient := F × F

def x : F := FreeGroup.of 0
def y : F := FreeGroup.of 1
def s : F := FreeGroup.of 2

def r₁ := ⁅x, y⁆
def r₂ := s*x*s⁻¹*y⁻¹
def r₃ := s*y*s⁻¹*(x*y)⁻¹

def generators : Fin 6 → Ambient
  | 0 => (x,x)
  | 1 => (y,y)
  | 2 => (s,s)
  | 3 => (r₁,1)
  | 4 => (r₂,1)
  | 5 => (r₃,1)

def H : Subgroup Ambient := Subgroup.closure (Set.range generators)

theorem fg : H.FG :=
  (Subgroup.fg_iff H).mpr ⟨_, rfl, Set.finite_range generators⟩

theorem generator_mem (i : Fin 6) : generators i ∈ H :=
  Subgroup.subset_closure ⟨i,rfl⟩

theorem diagonal (v : F) : (v,v) ∈ H := by
  induction v using FreeGroup.induction_on with
  | one => exact H.one_mem
  | of i =>
    fin_cases i
    · exact generator_mem 0
    · exact generator_mem 1
    · exact generator_mem 2
  | inv_of i ih => exact H.inv_mem ih
  | mul u v hu hv => exact H.mul_mem hu hv

theorem fst_surj : Function.Surjective (fun z : H => z.val.1) :=
  fun v => ⟨⟨(v,v), diagonal v⟩, rfl⟩

theorem snd_surj : Function.Surjective (fun z : H => z.val.2) :=
  fun v => ⟨⟨(v,v), diagonal v⟩, rfl⟩

abbrev R : Subgroup F := Subgroup.normalClosure {r₁, r₂, r₃}
abbrev Q := F ⧸ R
def rho : F →* Q := QuotientGroup.mk' R

theorem rho_eq_one (v : F) : rho v = 1 ↔ v ∈ R :=
  QuotientGroup.eq_one_iff v

theorem rho_r₁ : rho r₁ = 1 :=
  (rho_eq_one _).mpr (Subgroup.subset_normalClosure (by simp))
theorem rho_r₂ : rho r₂ = 1 :=
  (rho_eq_one _).mpr (Subgroup.subset_normalClosure (by simp))
theorem rho_r₃ : rho r₃ = 1 :=
  (rho_eq_one _).mpr (Subgroup.subset_normalClosure (by simp))

theorem left_rel {v : F} (hv : v ∈ R) : (v,1) ∈ H := by
  let K := H.comap (MonoidHom.inl F F)
  have hn : K.Normal := by
    constructor
    intro w hw g
    change (w, (1:F)) ∈ H at hw
    change (g*w*g⁻¹, (1:F)) ∈ H
    have e := H.mul_mem (H.mul_mem (diagonal g) hw) (H.inv_mem (diagonal g))
    change (g*w*g⁻¹, g*1*g⁻¹) ∈ H at e
    simpa using e
  have le : R ≤ K := by
    apply Subgroup.normalClosure_le_normal
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact generator_mem 3
    · exact generator_mem 4
    · exact generator_mem 5
  exact le hv

/-- Une paire est dans H exactement si les deux composantes ont même
image modulo les trois relations. -/
theorem mem_iff (u v : F) : (u,v) ∈ H ↔ rho u = rho v := by
  constructor
  · let T := (rho.comp (MonoidHom.fst F F)).eqLocus (rho.comp (MonoidHom.snd F F))
    have h : H ≤ T := by
      apply (Subgroup.closure_le T).mpr
      rintro _ ⟨i,rfl⟩
      change rho (generators i).1 = rho (generators i).2
      fin_cases i <;> simp [generators, rho_r₁, rho_r₂, rho_r₃]
    exact fun e => h e
  · intro e
    have hw : u*v⁻¹ ∈ R := by
      rw [← rho_eq_one, map_mul, map_inv, e, mul_inv_cancel]
    have h := H.mul_mem (left_rel hw) (diagonal v)
    change (u*v⁻¹*v, 1*v) ∈ H at h
    simpa using h

end
end XG.MW.Bad

