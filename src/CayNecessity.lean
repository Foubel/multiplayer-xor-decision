import CayNAverage
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
Le caractère construit modulo la taille du groupe est injectif sur chaque
2-sous-groupe. La nécessité utilise seulement les coefficients de degré deux.
-/
namespace XG.Cayley

variable {G : Type} [Group G]

namespace Nec
variable {H : Type} [Group H] (χ : G →* H)
    (hχ : ∀ b : G, b ≠ 1 → b*b = 1 → χ b ≠ 1)

include hχ in
theorem ker_two_pow (x : G) (hx : χ x = 1) (r : ℕ) (hr : x^(2^r) = 1) : x = 1 := by
  induction r with
  | zero => simpa using hr
  | succ r ih =>
    apply ih
    by_contra hn
    have e : x^(2^r) * x^(2^r) = 1 := by
      rw [← sq,← pow_mul,← pow_succ]
      exact hr
    apply hχ _ hn e
    rw [map_pow,hx,one_pow]

include hχ in
theorem cyclic_of_character [IsCyclic H] (P : Subgroup G) (h : IsPGroup 2 P) :
    IsCyclic P := by
  apply isCyclic_of_injective (χ.comp P.subtype)
  intro x y he
  obtain ⟨r,hr⟩ := h (x/y)
  have e : χ ((x/y : P) : G) = 1 := by
    rw [Subgroup.coe_div,map_div,div_eq_one]
    exact he
  have E : (((x/y : P) : G))^(2^r) = 1 := by rw [← P.coe_pow,hr,P.coe_one]
  exact div_eq_one.mp (Subtype.ext (ker_two_pow χ hχ _ e r E))

end Nec

/-- Une relation simultanée de profondeur trois avec un nombre impair de
O₁ impose la cyclicité de tous les Sylow 2 du groupe. -/
theorem necessary [Fintype G] (w : FreeGroup (Bool × G))
    (h : ∀ a : G, FreeGroup.map (questions a) w ∈ XG.delta (FreeGroup G) 3)
    (hu : sign w ≠ 1) : ∀ P : Sylow 2 G, IsCyclic P :=
  fun P => Nec.cyclic_of_character (Nec.character w h) (Nec.on_involution w h hu)
    P.toSubgroup P.isPGroup'

#print axioms XG.Cayley.necessary

end XG.Cayley
