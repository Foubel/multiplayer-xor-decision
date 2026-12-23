import ConeSkeleton

/-! Les passages du §8. Le représentant est par définition l'extrémité du
passage à temps un. Cela permet de maintenir un seul représentant par bord. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {U V S M : Finset (Fin k)} {r b t : ℕ}
variable {v : Vertices k m} {α σ β : Board q}

def extendTime (q : Table k m n) : G q (Fin k) →* G q (Fin k × Bool) :=
  pull q Prod.fst

def contract (q : Table k m n) (i : Fin k) : G q (Fin k) →* G q (Fin k × Bool) :=
  pull q (fun w : Fin k × Bool => if w.2 then i else w.1)

theorem section_extend (q : Table k m n) (t : Bool) (x) :
    sectionAt q t (extendTime q x) = x := by
  unfold sectionAt extendTime
  rw [pull_comp]
  exact pull_id _ _

theorem contract_low (q : Table k m n) (i : Fin k) (x) :
    sectionAt q false (contract q i x) = x := by
  unfold sectionAt contract
  rw [pull_comp]
  exact pull_id _ _

theorem contract_high {i : Fin k} {x} (e : vertex q i x = 1) :
    sectionAt q true (contract q i x) = 1 := by
  unfold sectionAt contract
  rw [pull_comp]
  change pull q (fun _ : Fin k => i) x = 1
  rw [pull_at,show eval q (fun _ => i) x = 1 from e,map_one]

theorem section_vertex {i : Fin k} (t : Bool) (x) :
    vertex q i (sectionAt q t x) = vertex q (i,t) x := vertex_pull q _ _ _

def centered (v : Vertices k m) (i : Fin k) (x : G q (Fin k)) :=
  x * (const q (Fin k) (v i))⁻¹

theorem centered_axis (v : Vertices k m) (i : Fin k) {x}
    (h : x ∈ axis q S (Fin k)) : centered v i x ∈ axis q S (Fin k) :=
  Subgroup.mul_mem _ h (Subgroup.inv_mem _ (const_axis q _ _ _))

theorem centered_vertex {i : Fin k} {x} (h : vertex q i x = v i) :
    vertex q i (centered v i x) = 1 := by
  unfold centered
  rw [map_mul,map_inv,vertex_const,h,mul_inv_cancel]

theorem centered_cancel (i : Fin k) :
    centered v i (α U) * (centered v i (σ U))⁻¹ = residue α σ U := by
  unfold centered residue
  rw [mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right]

theorem centered_level (i : Fin k) {x} (hx : x ∈ level q S (Fin k) b)
    (h : v i ∈ delta (FreeGroup (Fin m)) b) : centered v i x ∈ level q S (Fin k) b :=
  ⟨centered_axis v i hx.1, Subgroup.mul_mem _ hx.2
    (Subgroup.inv_mem _ (delta_map (const q (Fin k)) h))⟩

variable [NeZero k]

def anchor (S : Finset (Fin k)) : Fin k := if h : S.Nonempty then S.min' h else 0

theorem anchor_mem (h : 3 ≤ S.card) : anchor S ∈ S := by
  have hn := Finset.card_pos.mp (show 0 < S.card by omega)
  rw [anchor,dite_eq_left hn]
  exact S.min'_mem _

structure Passage (S : Finset (Fin k)) (b : ℕ) (v : Vertices k m)
    (σ : Board q) (P : Movie q) : Prop where
  lv : ∀ U, Face S U → P U ∈ level q S (Fin k × Bool) b
  coh : Coherent Prod.fst (Face S) P
  low : ∀ U, Face S U → Agree (Over U) (sectionAt q false (P U))
    (centered v (anchor S) (σ U))

def endpoint (P : Movie q) : Board q := fun U => sectionAt q true (P U)

omit [NeZero k] in
theorem Face.small (h : Face S U) (e : S.card = r) : Small r U := ⟨h.1,e ▸ h.2.2⟩

theorem initial_passage (sk : Skeleton r b v σ) (e : S.card = r) :
    ∃ P, Passage S b v σ P := by
  let P (U) := extendTime q (centered v (anchor S) (σ U))
  refine ⟨P,?_,?_,?_⟩
  · intro U hu
    have hu' := level_mono hu.2.1 (le_refl _) (sk.lv U (hu.small e))
    exact pull_level _ (centered_level _ hu' (sk.deep _))
  · intro U V hu hv sub
    have h := sk.coh (hu.small e) (hv.small e) sub
    have ht := h.mul (Agree.refl ((const q (Fin k) (v (anchor S)))⁻¹))
    exact ht.reindex (F := Box U) Prod.fst (fun _ hw => hw)
  · intro U _
    exact Agree.of_eq (section_extend _ _ _)

variable {P : Movie q}

theorem Passage.endpoint_coh (p : Passage S b v σ P) :
    Coherent id (Face S) (endpoint P) := by
  intro U V hu hv sub
  exact (p.coh hu hv sub).sectionAt true

theorem Passage.endpoint_lv (p : Passage S b v σ P) (hu : Face S U) :
    endpoint P U ∈ level q S (Fin k) b :=
  pull_level _ (p.lv U hu)

/-- L'accord du bas avec la famille centrée suffit à forcer la projection
constante dans le quotient, même si la face ne contient pas l'ancre. -/
theorem Passage.ker (p : Passage S b v σ P) (a : Aux v α)
    (sk : Skeleton r b v σ) (e : S.card = r) (hs : 3 ≤ S.card) (hu : Face S U) :
    P U ∈ K q S (Fin k × Bool) := by
  obtain ⟨i,hi⟩ := hu.1
  apply A_of_eval (p.lv _ hu).1 (Finset.Subset.refl _) (fun _ => (i,false))
  change proj q S (vertex q (i,false) (P U)) = 1
  rw [← section_vertex, (p.low U hu).at_point hi, centered, map_mul, map_inv, vertex_const,
      sk.atV U (hu.small e) i hi,map_mul,map_inv,
      a.same (hu.2.1 hi) (anchor_mem hs),mul_inv_cancel]

theorem Passage.endpoint_ker (p : Passage S b v σ P) (a : Aux v α)
    (sk : Skeleton r b v σ) (e : S.card = r) (hs : 3 ≤ S.card) (hu : Face S U) :
    endpoint P U ∈ K q S (Fin k) := pull_A _ (p.ker a sk e hs hu)

end
end XG.Grid
