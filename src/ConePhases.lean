import ConeStage
import ConeTransport

/-! Traitement des blocs dans l'ordre des inclusions inverses. Le passage
d'une taille à la suivante emploie la profondeur calculée par le programme. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {r b h : ℕ} {v : Vertices k m} {α σ : Board q}
variable {M : Finset (Fin k)} {L : List (Finset (Fin k))}

structure Schedule (r : ℕ) (L : List (Finset (Fin k))) : Prop where
  large : ∀ M ∈ L, r ≤ M.card
  sorted : L.Pairwise (fun M T => T.card ≤ M.card)
  old : ∀ P, Done r L P → ∀ M ∈ L, ¬P ⊆ M

theorem schedule (k r : ℕ) : Schedule r (blocks k r) where
  large _ h := mem_blocks.mp h
  sorted := order_blocks k r
  old _ h := (h.2 (mem_blocks.mpr h.1)).elim

theorem Schedule.head (s : Schedule r (M::L)) : Order r M L := by
  have large := s.large M List.mem_cons_self
  refine ⟨large,fun P hp => s.old P hp M List.mem_cons_self,?_⟩
  intro i hi
  have he := Finset.card_insert_of_notMem hi
  refine ⟨by omega,?_⟩
  intro e
  rcases List.mem_cons.mp e with eq | tail
  · have := congrArg Finset.card eq
    omega
  · have := (List.pairwise_cons.mp s.sorted).1 _ tail
    omega

theorem Schedule.tail (s : Schedule r (M::L)) : Schedule r L := by
  obtain ⟨small,sorted⟩ := List.pairwise_cons.mp s.sorted
  refine ⟨fun T h => s.large _ (List.mem_cons_of_mem _ h), sorted, ?_⟩
  intro P hp N hn sub
  by_cases eq : P = M
  · subst P
    have e := Finset.eq_of_subset_of_card_le sub (small N hn)
    exact hp.2 (e.symm ▸ hn)
  · apply s.old P ⟨hp.1,by simpa [eq] using hp.2⟩ N (List.mem_cons_of_mem _ hn)
    exact sub

variable [NeZero k]

theorem Stage.all_blocks (a : Aux v α) (corr : HasCorrections q) (hr : 3 ≤ r)
    (hb : 2 ≤ b) (sched : Schedule r L)
    (st : Stage v r (L.foldr blockCost b) (Saved q r L (L.foldr blockCost b))) :
    Stage v r b (Saved q r [] b) := by
  induction L with
  | nil => exact st
  | cons M L ih =>
    exact ih sched.tail (Stage.block a corr hr sched.head (hb.trans (fold_ge L b)) st)

theorem Skeleton.begin_phase (sk : Skeleton r b v σ) :
    Stage v r b (Saved q r (blocks k r) b) := by
  refine ⟨σ,sk,?_⟩
  intro S hs
  obtain ⟨P,p⟩ := initial_passage sk hs
  exact ⟨P,p,fun _ _ _ hp => (hp.2 (mem_blocks.mpr hp.1)).elim⟩

theorem Stage.finish_phase (fill : FillK q) (hr : 3 ≤ r) (hh : 2 ≤ h)
    (st : Stage v r (coneQ (r-2) h) (Saved q r [] (coneQ (r-2) h))) :
    ∃ τ : Board q, Skeleton (r+1) h v τ := by
  obtain ⟨σ,sk,h⟩ := st
  apply sk.attach hr (coneQ_ge _ _)
  intro S hs
  obtain ⟨P,p,hP⟩ := h S hs
  apply p.attach sk fill (by omega) hh (by rw [hs])
  intro U hu
  exact hP U hu S ⟨hs.ge, List.not_mem_nil⟩ (Finset.Subset.refl _)

theorem Skeleton.phase (a : Aux v α) (corr : HasCorrections q) (fill : FillK q)
    (hr : 3 ≤ r) (hh : 2 ≤ h) (sk : Skeleton r (phaseCost k r h) v σ) :
    ∃ τ : Board q, Skeleton (r+1) h v τ :=
  Stage.finish_phase fill hr hh (Stage.all_blocks a corr hr
    (hh.trans (coneQ_ge _ _)) (schedule k r) sk.begin_phase)

theorem Skeleton.run (a : Aux v α) (corr : HasCorrections q) (fill : FillK q)
    (d : ℕ) (hh : 2 ≤ h) (sk : Skeleton 3 (runCost k d h) v σ) :
    ∃ τ : Board q, Skeleton (d+3) h v τ := by
  induction d generalizing h with
  | zero => exact ⟨σ,sk⟩
  | succ d ih =>
    obtain ⟨τ,hτ⟩ := ih (hh.trans (phase_ge k (d+3) h)) sk
    rw [show d+1+3 = (d+3)+1 by omega]
    exact hτ.phase a corr fill (by omega) hh

#print axioms XG.Grid.Skeleton.run

end
end XG.Grid
