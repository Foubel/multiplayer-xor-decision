import ConeExtend

/-! Squelette, sommets et résidu global. Les formules se font dans le libre
sur le tableau complet, l'accord des valeurs locales est testé sur leurs faces. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {U V S M : Finset (Fin k)} {r b t : ℕ}

abbrev Vertices (k m : ℕ) := Fin k → FreeGroup (Fin m)

structure Aux (v : Vertices k m) (α : Board q) : Prop where
  ax : ∀ U, U.Nonempty → α U ∈ axis q U (Fin k)
  coh : Coherent id Finset.Nonempty α
  atV : ∀ U, U.Nonempty → ∀ i ∈ U, vertex q i (α U) = v i

structure Skeleton (r b : ℕ) (v : Vertices k m) (σ : Board q) : Prop where
  deep : ∀ i, v i ∈ delta (FreeGroup (Fin m)) b
  lv : ∀ U, Small r U → σ U ∈ level q U (Fin k) b
  coh : Coherent id (Small r) σ
  atV : ∀ U, Small r U → ∀ i ∈ U, vertex q i (σ U) = v i

def residue (α σ : Board q) : Board q := fun U => α U * (σ U)⁻¹
def modify (β σ : Board q) : Board q := fun U => β U * σ U

variable {v : Vertices k m} {α σ β : Board q}

theorem Aux.same (h : Aux v α) {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) :
    proj q S (v i) = proj q S (v j) := by
  have hn : S.Nonempty := ⟨i,hi⟩
  rw [← h.atV S hn i hi, ← h.atV S hn j hj]
  exact proj_eval_axis (h.ax S hn) (Finset.Subset.refl _) _ _

theorem Skeleton.residual (s : Skeleton r b v σ) (a : Aux v α) :
    Residual r (residue α σ) := by
  constructor
  · intro U V hu hv h
    exact (a.coh hu.1 hv.1 h).mul (s.coh hu hv h).inv
  · intro U hu
    obtain ⟨i,hi⟩ := hu.1
    have ax : residue α σ U ∈ axis q U (Fin k) :=
      Subgroup.mul_mem _ (a.ax U hu.1) (Subgroup.inv_mem _ (s.lv U hu).1)
    apply A_of_eval ax (Finset.Subset.refl _) (fun _ => i)
    change proj q U (vertex q i (α U * (σ U)⁻¹)) = 1
    rw [map_mul, map_inv, a.atV U hu.1 i hi, s.atV U hu i hi, mul_inv_cancel,map_one]

theorem residue_singleton (s : Skeleton r b v σ) (a : Aux v α) {i : Fin k}
    (hi : Small r {i}) : vertex q i (residue α σ {i}) = 1 := by
  unfold residue
  rw [map_mul, map_inv, a.atV _ hi.1 _ (Finset.mem_singleton_self _),
      s.atV _ hi _ (Finset.mem_singleton_self _), mul_inv_cancel]

theorem Correction.vertex_one {X : Type} [Nonempty X] (C : Correction q M b)
    {x : G q X} (hx : x ∈ A q M M X) {i : X} (e : vertex q i x = 1) :
    vertex q i (C.C start x) = 1 := by
  let f : Unit → X := fun _ => i
  have hf : pull q f x = 1 := by
    unfold f
    rw [pull_at,show eval q (fun _ => i) x = 1 from e,map_one]
  rw [← show vertex q () (pull q f (C.C start x)) = vertex q i (C.C start x)
      from vertex_pull q () f _, C.pull_start f hx, hf, C.one, map_one]

variable [NeZero k] {C : Correction q M t}

theorem Extended.vertex (ext : Extended C r (residue α σ) β)
    (s : Skeleton r b v σ) (a : Aux v α)
    (hu : Need M r U) (hr : 2 ≤ r) {i : Fin k} (hi : i ∈ U) :
    Grid.vertex q i (β U) = 1 := by
  have h : Small r {i} := ⟨Finset.singleton_nonempty _, by rw [Finset.card_singleton]; omega⟩
  have hv := (ext.coh h.need hu (Finset.singleton_subset_iff.mpr hi)).at_point
    (x := i) (Finset.mem_singleton_self _)
  rw [← hv]
  by_cases e : i ∈ M
  · have sub := Finset.singleton_subset_iff.mpr e
    rw [ext.inside _ h.need sub]
    exact C.vertex_one (A_mono sub sub ((s.residual a).ker _ h)) (residue_singleton s a h)
  · rw [ext.outside _ h.need (Finset.disjoint_singleton_left.mpr e),map_one]

theorem Skeleton.modify (s : Skeleton r b v σ) (a : Aux v α)
    (ext : Extended C r (residue α σ) β) (hr : 2 ≤ r) (ht : t ≤ b) :
    Skeleton r t v (Grid.modify β σ) := by
  refine ⟨fun i => delta_anti ht (s.deep i), ?_, ?_, ?_⟩
  · intro U hu
    exact Subgroup.mul_mem _ (level_anti (Nat.le_succ t) (ext.lv U hu.need))
      (level_anti ht (s.lv U hu))
  · intro U V hu hv sub
    exact (ext.coh hu.need hv.need sub).mul (s.coh hu hv sub)
  · intro U hu i hi
    unfold Grid.modify
    rw [map_mul, ext.vertex s a hu.need hr hi, one_mul, s.atV _ hu i hi]

end
end XG.Grid
