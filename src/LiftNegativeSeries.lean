import LiftNegativeClosure

/-! Computing the lower central series inside a finite ambient group.
The series is that of the generated subgroup, so correlations between
the different readings of one generator are retained. -/
namespace XG.LiftRun.Neg
open scoped commutatorElement

variable {G : Type} [Group G] [DecidableEq G] [Finite G]

def step (s z : Finset G) : Finset G :=
  span ((z.product s).image fun p => ⁅p.1,p.2⁆)

theorem mem_step {s z : Finset G} {S Z : Subgroup G}
    (hs : ∀ x, x ∈ s ↔ x ∈ S) (hz : ∀ x, x ∈ z ↔ x ∈ Z) (x : G) :
    x ∈ step s z ↔ x ∈ ⁅Z,S⁆ := by
  rw [step,mem_span,Subgroup.commutator_def]
  have e : (↑((z.product s).image fun p => ⁅p.1,p.2⁆) : Set G) =
      {g | ∃ a ∈ Z, ∃ b ∈ S, ⁅a,b⁆ = g} := by
    ext g
    simp only [Finset.mem_coe,Finset.mem_image,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a,b⟩,hab,he⟩
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
      exact ⟨a,(hz a).mp ha,b,(hs b).mp hb,he⟩
    · rintro ⟨a,ha,b,hb,he⟩
      exact ⟨(a,b),Finset.mem_product.mpr ⟨(hz a).mpr ha,(hs b).mpr hb⟩,he⟩
  rw [e]

def descend (s : Finset G) : ℕ → Finset G → Finset G
  | 0, z => z
  | n+1, z =>
    let y := step s z
    if y = z then z else descend s n y

theorem descend_eq (s : Finset G) (n : ℕ) (z : Finset G) :
    descend s n z = (step s)^[n] z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [descend,Function.iterate_succ_apply]
    split
    · rename_i h
      rw [h,Function.iterate_fixed h]
    · exact ih _

def lower (s : Finset G) (n : ℕ) : Finset G := descend s n s

theorem mem_lower {s : Finset G} {S : Subgroup G} (hs : ∀ x, x ∈ s ↔ x ∈ S)
    (n : ℕ) (x : G) : x ∈ lower s n ↔ x ∈ S.lowerCentralSeries n := by
  rw [lower,descend_eq]
  induction n generalizing x with
  | zero => exact hs x
  | succ n ih =>
    rw [Function.iterate_succ_apply',Subgroup.lowerCentralSeries_succ]
    exact mem_step hs ih x

variable {m : ℕ} (T : FreeGroup (Fin m) →* G)

def generated : Finset G := span (Finset.univ.image fun j => T (FreeGroup.of j))

theorem mem_generated (x : G) : x ∈ generated T ↔ x ∈ T.range := by
  let s := Finset.univ.image fun j => T (FreeGroup.of j)
  have he : Subgroup.closure (s : Set G) = T.range := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_
    · intro y hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨_,rfl⟩
    · rintro _ ⟨w,rfl⟩
      induction w using FreeGroup.induction_on with
      | one => rw [map_one]; exact Subgroup.one_mem _
      | of i => exact Subgroup.subset_closure (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      | inv_of i h => rw [map_inv]; exact Subgroup.inv_mem _ h
      | mul _ _ h₁ h₂ => rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂
  rw [generated,mem_span]
  rw [← he]

theorem image_gamma (t : ℕ) (x : G) :
    x ∈ lower (generated T) (t-1) ↔ ∃ v ∈ MW.gamma (FreeGroup (Fin m)) t, T v = x := by
  rw [mem_lower (mem_generated T),← Subgroup.mem_map,MW.gamma,
    Subgroup.map_lowerCentralSeries,Subgroup.map_top]

#print axioms image_gamma
end XG.LiftRun.Neg
