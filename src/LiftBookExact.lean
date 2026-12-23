import LiftBookChain

/-! Exact chains exist for an arbitrary finite quotient. -/
namespace XG.LiftRun.Book
open scoped commutatorElement

variable {b : RawGroup} {G : Type} [Group G] {σ : G → ℕ} (h : Rep b σ)
  {k t m : ℕ}

def Shows (σ : G → ℕ) (H : Subgroup (Fin k → G)) (l : Layer) :=
  ∀ u, u ∈ l ↔ ∃ x ∈ H, draw σ x = u

theorem listing [Finite G] (σ : G → ℕ) (H : Subgroup (Fin k → G)) :
    ∃ l, Shows σ H l := by
  classical
  let Z : Set Vec := draw σ '' (H : Set (Fin k → G))
  have hz : Z.Finite := (Set.toFinite (H : Set (Fin k → G))).image _
  refine ⟨hz.toFinset.toList,fun u => ?_⟩
  rw [Finset.mem_toList,Set.Finite.mem_toFinset]
  rfl

include h
theorem shows_group {H : Subgroup (Fin k → G)} {l : Layer} (hs : Shows σ H l) :
    isGroup b k l := by
  refine ⟨(hs _).mpr ⟨_,H.one_mem,draw_one h⟩,?_⟩
  intro u hu v hv
  obtain ⟨x,hx,rfl⟩ := (hs u).mp hu
  obtain ⟨y,hy,rfl⟩ := (hs v).mp hv
  exact (hs _).mpr ⟨_,H.div_mem hx hy,draw_quot h x y⟩

theorem shows_step {H : Subgroup (Fin k → G)} {s x y : Layer} (j : ℕ) (hs : Shows σ H s)
    (hx : Shows σ (H.lowerCentralSeries j) x)
    (hy : Shows σ (H.lowerCentralSeries (j+1)) y) : step b k s x y := by
  intro u hu v hv
  obtain ⟨a,ha,rfl⟩ := (hx u).mp hu
  obtain ⟨b,hb,rfl⟩ := (hs v).mp hv
  apply (hy _).mpr
  rw [Subgroup.lowerCentralSeries_succ]
  exact ⟨_,Subgroup.commutator_mem_commutator ha hb,draw_comm h a b⟩

theorem exact_chain [Finite G] (ht : 0 < t) (H : Subgroup (Fin k → G)) :
    ∃ c : Chain, series b k t c ∧
      ∀ j < t, ∀ x : Fin k → G,
        draw σ x ∈ line c j ↔ x ∈ H.lowerCentralSeries j := by
  choose L hL using fun j => listing σ (H.lowerCentralSeries j)
  let c := (List.range t).map L
  have E (j) (hj : j < t) : Shows σ (H.lowerCentralSeries j) (line c j) := by
    have e : line c j = L j := by simp [line,c,List.getD_eq_getElem?_getD,hj]
    rw [e]
    exact hL j
  refine ⟨c,⟨fun j hj => shows_group h (E _ hj),?_⟩,?_⟩
  · intro j hj
    exact shows_step h j (E 0 ht) (E j (by omega)) (E _ (by omega))
  · intro j hj x
    refine ⟨fun hx => ?_,fun hx => (E _ hj _).mpr ⟨x,hx,rfl⟩⟩
    obtain ⟨y,hy,he⟩ := (E _ hj _).mp hx
    exact draw_inj h he ▸ hy

#print axioms exact_chain
end XG.LiftRun.Book
