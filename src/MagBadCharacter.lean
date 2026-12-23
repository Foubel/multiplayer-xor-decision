import MagBadQuaternion

/-!
Le caractère binaire est extrait de la différence centrale des images
des deux coordonnées. On vérifie l'existence sur le sous-groupe engendré,
puis l'unicité sur chaque couple.
-/

namespace XG.MW.Bad
noncomputable section
open scoped commutatorElement

def sign (t : ZMod 2) : L := if t = 0 then 1 else Z

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]

@[simp] theorem sign_one : sign 1 = Z := by simp [sign]

theorem binary : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    simp [flip_sq, show (1 : ZMod 2) + 1 = 0 by decide]

theorem sign_inj : Function.Injective sign := by
  intro a b
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;>
    simp [flip_ne, Ne.symm flip_ne]

theorem sign_commutes (t : ZMod 2) (g : F) : Commute (sign t) (phi g) := by
  unfold sign
  split
  · exact Commute.one_left _
  · exact flip_commutes g

def Tagged (z : Ambient) (t : ZMod 2) : Prop := phi z.1 = sign t * phi z.2

theorem Tagged.unique {z : Ambient} {t u : ZMod 2} (a : Tagged z t) (b : Tagged z u) :
    t = u :=
  sign_inj (mul_right_cancel (a.symm.trans b))

theorem Tagged.mul {z z' : Ambient} {t t' : ZMod 2} (h : Tagged z t) (h' : Tagged z' t') :
    Tagged (z*z') (t+t') := by
  change phi (z.1*z'.1) = sign (t+t') * phi (z.2*z'.2)
  unfold Tagged at h h'
  rw [map_mul, map_mul, h, h', sign_add]
  simp only [mul_assoc]
  rw [← mul_assoc (phi z.2), ← (sign_commutes t' z.2).eq, mul_assoc]

theorem Tagged.inv {z : Ambient} {t : ZMod 2} (h : Tagged z t) :
    Tagged z⁻¹ (-t) := by
  have e : sign (-t) = (sign t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← sign_add, neg_add_cancel, sign_zero]
  change phi z.1⁻¹ = sign (-t) * phi z.2⁻¹
  unfold Tagged at h
  rw [map_inv, map_inv, h, mul_inv_rev, e]
  exact ((sign_commutes t z.2).inv_left.inv_right).eq.symm

def tagged : Subgroup Ambient where
  carrier := {z | ∃ t, Tagged z t}
  one_mem' := ⟨0, by simp [Tagged]⟩
  mul_mem' := by
    rintro z w ⟨t,h⟩ ⟨u,i⟩
    exact ⟨_, h.mul i⟩
  inv_mem' := by
    rintro z ⟨t,h⟩
    exact ⟨_, h.inv⟩

def label (i : Fin 6) : ZMod 2 := if i=3 then 1 else 0

theorem gens_tag (i : Fin 6) : Tagged (generators i) (label i) := by
  fin_cases i <;> simp [Tagged, generators, label, phi_r₁, phi_r₂, phi_r₃]

theorem exists_tag (z : H) : ∃ t, Tagged z.val t := by
  have le : H ≤ tagged := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_, gens_tag i⟩
  exact le z.property

def value (z : H) : ZMod 2 := (exists_tag z).choose

theorem value_spec (z : H) : Tagged z.val (value z) := (exists_tag z).choose_spec

def chi : H →* Multiplicative (ZMod 2) where
  toFun z := Multiplicative.ofAdd (value z)
  map_one' := congrArg Multiplicative.ofAdd ((value_spec 1).unique
    (show Tagged 1 0 by simp [Tagged]))
  map_mul' z z' := congrArg Multiplicative.ofAdd
    ((value_spec (z*z')).unique ((value_spec z).mul (value_spec z')))

theorem chi_gens (i : Fin 6) :
    chi ⟨generators i, generator_mem i⟩ = Multiplicative.ofAdd (label i) :=
  congrArg Multiplicative.ofAdd ((value_spec ⟨_, generator_mem i⟩).unique (gens_tag i))

theorem chi_w (m : ℕ) :
    chi ⟨(w m,1), w_mem m⟩ = Multiplicative.ofAdd (1 : ZMod 2) := by
  apply congrArg Multiplicative.ofAdd
  apply (value_spec ⟨_, w_mem m⟩).unique
  change Tagged (w m,1) 1
  simp [Tagged, phi_w]

theorem chi_kills : gamma H 2 ≤ chi.ker := by
  change ⁅(⊤ : Subgroup H),⊤⁆ ≤ _
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

end
end XG.MW.Bad

