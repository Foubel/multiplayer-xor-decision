import MagnusWitt
import LiftRun

/-! Executable finite subgroup generation by closure under quotients.
The cardinality of the ambient group is used only for termination.
The algorithm works with generated elements throughout. -/
namespace XG.LiftRun.Neg
variable {G : Type} [Group G] [DecidableEq G]

def expand (s : Finset G) : Finset G :=
  insert 1 (s ∪ (s.product s).image fun p => p.1 / p.2)

theorem subset_expand (s : Finset G) : s ⊆ expand s :=
  fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)

theorem closure_expand (s : Finset G) :
    Subgroup.closure (expand s : Set G) = Subgroup.closure (s : Set G) := by
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (Subgroup.closure_mono (subset_expand s))
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact Subgroup.one_mem _
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Subgroup.subset_closure hx
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact Subgroup.div_mem _ (Subgroup.subset_closure ha) (Subgroup.subset_closure hb)

theorem stable {s : Finset G} (h : expand s = s) (x : G) :
    x ∈ s ↔ x ∈ Subgroup.closure (s : Set G) := by
  have one : (1 : G) ∈ s := h ▸ Finset.mem_insert_self _ _
  have div {a b : G} (ha : a ∈ s) (hb : b ∈ s) : a / b ∈ s := by
    rw [← h]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩))
  have inv {a : G} (ha : a ∈ s) : a⁻¹ ∈ s := by simpa using div one ha
  let H : Subgroup G := {
    carrier := s
    one_mem' := one
    inv_mem' := inv
    mul_mem' := fun {a b} ha hb => by
      change a*b ∈ s
      simpa using div ha (inv hb)
  }
  exact ⟨fun hx => Subgroup.subset_closure hx,
    fun hx => (Subgroup.closure_le H).mpr (fun _ ha => ha) hx⟩

theorem decrease [Finite G] (s : Finset G) (h : expand s ≠ s) :
    Nat.card G - (expand s).card < Nat.card G - s.card := by
  have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_expand s,h.symm⟩)
  let := Fintype.ofFinite G
  have ub := (expand s).card_le_univ
  rw [Nat.card_eq_fintype_card]
  omega

def saturate [Finite G] (s : Finset G) :
    {z : Finset G // ∀ x, x ∈ z ↔ x ∈ Subgroup.closure (s : Set G)} :=
  if h : expand s = s then ⟨s,stable h⟩
  else
    let z := saturate (expand s)
    ⟨z.val,by rw [← closure_expand s]; exact z.property⟩
termination_by Nat.card G - s.card
decreasing_by exact decrease _ h

variable [Finite G]

def span (s : Finset G) : Finset G := (saturate s).val

theorem mem_span (s : Finset G) (x : G) :
    x ∈ span s ↔ x ∈ Subgroup.closure (s : Set G) := (saturate s).property x

#print axioms mem_span
end XG.LiftRun.Neg
