import LiftDetect
import LiftRun
import MagnusWitt

/-! A relative separability consequence of the lifting theorem for
letter tables. One input word of the column group is essential. The
comparator is not an arbitrary tuple of target words. -/
namespace XG.LiftRun
open FinDet
variable {k m n : ℕ} (q : Table k m n) (t : ℕ)

/-- Membership in the image of any subgroup containing Δ_t, tested
inside the image of the table, has a finite negative certificate. -/
theorem closed (ht : 2 ≤ t) (S : Subgroup (FreeGroup (Fin m)))
    (hs : delta _ t ≤ S) (w : FreeGroup (Fin m)) :
    (∃ v ∈ S, ∀ i, FreeGroup.map (q i) v = FreeGroup.map (q i) w) ↔
      ∀ (G : Type) [Group G] [Finite G] (f : FreeGroup (Fin n) →* G),
        ∃ v ∈ S, ∀ i, f (FreeGroup.map (q i) v) = f (FreeGroup.map (q i) w) := by
  constructor
  · rintro ⟨v,hv,he⟩ G _ _ f
    exact ⟨v,hv,fun i => congrArg f (he i)⟩
  intro h
  obtain ⟨y,hy,hwy⟩ := approximate q S w h (Grid.bound k t)
  have hk : 0 < Grid.bound k t := lt_of_lt_of_le (by omega) (XG.lifting.1 _ _ ht)
  obtain ⟨z,hz,he⟩ := XG.lifting.2 q t ht (w*y⁻¹) fun i =>
    (delta_deep hk).mp ((mem_stage q _).mp hwy i)
  refine ⟨z*y,S.mul_mem (hs ((delta_deep (by omega : 0 < t)).mpr hz)) hy,fun i => ?_⟩
  rw [map_mul,he,map_mul,map_inv,inv_mul_cancel_right]

/-- At every depth, all failures to lift are witnessed in a common
finite quotient of the question alphabet, regardless of connectivity. -/
theorem no_lift (w : Letters m) (ht : 2 ≤ t) :
    (¬ ∃ v, Solves q t w v) ↔
      ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : FreeGroup (Fin n) →* G),
        ∀ v ∈ MW.gamma (FreeGroup (Fin m)) t,
          ¬ (∀ i, f (FreeGroup.map (q i) v) = f (FreeGroup.map (q i) (FreeGroup.mk w))) := by
  have E : (∃ v, Solves q t w v) ↔
      ∃ v ∈ delta (FreeGroup (Fin m)) t,
        ∀ i, FreeGroup.map (q i) v = FreeGroup.map (q i) (FreeGroup.mk w) := by
    constructor
    · rintro ⟨v,hv,he⟩
      exact ⟨_,(delta_deep (by omega : 0 < t)).mpr hv,he⟩
    · rintro ⟨v,hv,he⟩
      refine ⟨v.toWord,?_⟩
      rw [Solves,FreeGroup.mk_toWord]
      exact ⟨(delta_deep (by omega : 0 < t)).mp hv,he⟩
  rw [E,closed q t ht _ le_rfl,MW.magnus_witt]
  constructor
  · intro hn
    by_contra he
    apply hn
    intro G g F f
    by_contra hx
    exact he ⟨G,g,F,f,fun v hv h => hx ⟨v,hv,h⟩⟩
  · rintro ⟨G,g,F,f,h⟩ he
    obtain ⟨v,hv,hp⟩ := he G f
    exact h v hv hp

#print axioms closed
#print axioms no_lift
end XG.LiftRun
