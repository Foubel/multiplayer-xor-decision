import ConeSkeleton

/-! Initialisation du relèvement. Les arêtes entre les sommets du squelette
sont profondes. La famille auxiliaire sur toutes les parties peut avoir profondeur 1. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {U V : Finset (Fin k)} {s : ℕ}
variable {v : Vertices k m} {x : FreeGroup (Fin m)}

def chi (i j : Fin k) : Bool := decide (j = i)

namespace Initial

def factor (E : Fin k → G q Bool) (U : Finset (Fin k)) (i : Fin k) :=
  if i ∈ U then pull q (chi i) (E i) else 1

structure Edges (q : Table k m n) (x : FreeGroup (Fin m)) (v : Vertices k m)
    (E : Fin k → G q Bool) : Prop where
  ax : ∀ i, E i ∈ axis q {i} Bool
  start : ∀ i, vertex q false (E i) = 1
  finish : ∀ i, vertex q true (E i) = x⁻¹ * v i

variable {E : Fin k → G q Bool}

theorem edges (q : Table k m n) (x : FreeGroup (Fin m)) (v : Vertices k m)
    (h : ∀ i, FreeGroup.map (q i) (v i) = FreeGroup.map (q i) x) :
    ∃ E, Edges q x v E := by
  have one (i) : ∃ e ∈ axis q {i} Bool, vertex q false e = 1 ∧ vertex q true e = x⁻¹ * v i := by
    have e := proj_of_read q (Finset.mem_singleton_self i) (h i).symm
    obtain ⟨z,hz,_,e₀,e₁⟩ := edge q (all_one _) (all_one _) e
    refine ⟨(const q Bool x)⁻¹ * z, Subgroup.mul_mem _ (Subgroup.inv_mem _
      (const_axis q _ _ _)) hz, ?_, ?_⟩
    · rw [map_mul,map_inv,vertex_const,e₀,inv_mul_cancel]
    · rw [map_mul,map_inv,vertex_const,e₁]
  exact ⟨fun i => (one i).choose,fun i => (one i).choose_spec.1,
    fun i => (one i).choose_spec.2.1,fun i => (one i).choose_spec.2.2⟩

theorem Edges.axis (h : Edges q x v E) (U : Finset (Fin k)) (i : Fin k) :
    factor E U i ∈ Grid.axis q U (Fin k) := by
  unfold factor
  split
  · exact axis_mono (Finset.singleton_subset_iff.mpr ‹_›) (pull_axis _ (h.ax i))
  · exact Subgroup.one_mem _

theorem Edges.agree (h : Edges q x v E) (s : U ⊆ V) (i : Fin k) :
    Agree (Over U) (factor E U i) (factor E V i) := by
  by_cases hu : i ∈ U
  · simp only [factor,ite_eq_left hu,ite_eq_left (s hu)]
    exact Agree.refl _
  by_cases hv : i ∈ V
  · simp only [factor,ite_eq_right hu,ite_eq_left hv]
    intro Y _ f hf
    have e : chi i ∘ f = fun _ => false := by
      funext y
      have ne : f y ≠ i := fun e => hu (e ▸ (show f y ∈ U from hf y))
      simp [chi,ne]
    rw [map_one,pull_comp,e,pull_at,show eval q (fun _ => false) (E i) = 1 from h.start i,
        map_one]
  · simp only [factor,ite_eq_right hu,ite_eq_right hv]
    exact Agree.refl _

def product (E : Fin k → G q Bool) (U : Finset (Fin k)) (l : List (Fin k)) :=
  (l.map (factor E U)).prod

theorem Edges.product_axis (h : Edges q x v E) (U : Finset (Fin k)) (l : List (Fin k)) :
    product E U l ∈ Grid.axis q U (Fin k) := by
  induction l with
  | nil => exact Subgroup.one_mem _
  | cons i l ih => exact Subgroup.mul_mem _ (h.axis U i) ih

theorem Edges.product_agree (h : Edges q x v E) (s : U ⊆ V) (l : List (Fin k)) :
    Agree (Over U) (product E U l) (product E V l) := by
  induction l with
  | nil => exact Agree.refl _
  | cons i l ih => exact (h.agree s i).mul ih

theorem Edges.term (h : Edges q x v E) {j : Fin k} (hj : j ∈ U) (i : Fin k) :
    vertex q j (factor E U i) = if j = i then x⁻¹ * v j else 1 := by
  by_cases e : j = i
  · subst i
    simp [factor,hj,vertex_pull,chi,h.finish]
  · by_cases hi : i ∈ U
    · simp [factor,hi,vertex_pull,chi,e,h.start]
    · simp [factor,hi,e]

theorem Edges.product_vertex (h : Edges q x v E) {j : Fin k} (hj : j ∈ U)
    (l : List (Fin k)) (nd : l.Nodup) :
    vertex q j (product E U l) = if j ∈ l then x⁻¹ * v j else 1 := by
  induction l with
  | nil => simp [product]
  | cons i l ih =>
    obtain ⟨ni,d⟩ := List.nodup_cons.mp nd
    change vertex q j (factor E U i * product E U l) = _
    rw [map_mul,h.term hj,ih d]
    by_cases e : j = i
    · subst j
      simp [ni]
    · simp [e]

end Initial

theorem auxiliary (q : Table k m n) (x : FreeGroup (Fin m)) (v : Vertices k m)
    (h : ∀ i, FreeGroup.map (q i) (v i) = FreeGroup.map (q i) x) :
    ∃ α, Aux (q := q) v α := by
  obtain ⟨E,e⟩ := Initial.edges q x v h
  let α (U : Finset (Fin k)) := const q (Fin k) x * Initial.product E U (List.finRange k)
  refine ⟨α, fun U _ => Subgroup.mul_mem _ (const_axis q _ _ _) (e.product_axis U _), ?_, ?_⟩
  · intro U V _ _ s
    exact (Agree.refl _).mul (e.product_agree s _)
  · intro U _ i hi
    unfold α
    rw [map_mul,vertex_const,e.product_vertex hi _ (List.nodup_finRange k),
        ite_eq_left (List.mem_finRange i),mul_inv_cancel_left]

theorem initial_face {α : Board q} (a : Aux v α)
    (d : ∀ i, v i ∈ delta (FreeGroup (Fin m)) s) (hu : Small 3 U) :
    ∃ z ∈ level q U (Fin k) s, ∀ i ∈ U, vertex q i z = v i := by
  have hc : U.card = 1 ∨ U.card = 2 := by
    have := Finset.card_pos.mpr hu.1
    have := hu.2
    omega
  rcases hc with h | h
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    refine ⟨_,⟨const_axis q _ _ _,delta_map (const q (Fin k)) (d i)⟩, ?_⟩
    intro j hj
    rw [Finset.mem_singleton.mp hj,vertex_const]
  · obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp h
    have e := a.same (S := {i,j}) (i := i) (j := j) (by simp) (by simp)
    obtain ⟨z,hz,dz,h₀,h₁⟩ := edge q (d _) (d _) e
    refine ⟨_,pull_level (chi j) (show z ∈ level q {i,j} Bool s from ⟨hz,dz⟩), ?_⟩
    intro l hl
    rw [vertex_pull]
    rcases (show l = i ∨ l = j by simpa using hl) with rfl | rfl
    · simpa [chi,ne] using h₀
    · simpa [chi] using h₁

theorem initial {α : Board q} (a : Aux v α)
    (d : ∀ i, v i ∈ delta (FreeGroup (Fin m)) s) :
    ∃ σ, Skeleton (q := q) 3 s v σ := by
  classical
  let σ (U : Finset (Fin k)) := if h : Small 3 U then (initial_face a d h).choose else 1
  have spec (U) (h : Small 3 U) :
      σ U ∈ level q U (Fin k) s ∧ ∀ i ∈ U, vertex q i (σ U) = v i := by
    unfold σ
    rw [dite_eq_left h]
    exact (initial_face a d h).choose_spec
  refine ⟨σ,d,fun U hu => (spec U hu).1,?_,fun U hu => (spec U hu).2⟩
  intro U V hu hv sub
  by_cases e : V.card ≤ U.card
  · rw [Finset.eq_of_subset_of_card_le sub e]
    exact Agree.refl _
  have one : U.card = 1 := by
    have := Finset.card_pos.mpr hu.1
    have := hv.2
    omega
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
  have he := ((spec _ hu).2 i (Finset.mem_singleton_self _)).trans
    ((spec _ hv).2 i (Finset.singleton_subset_iff.mp sub)).symm
  exact (Agree.of_point he).mono (fun _ h => Finset.mem_singleton.mp h)

end
end XG.Grid
