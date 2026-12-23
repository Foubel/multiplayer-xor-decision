import MagBad
import Lattices

/-!
Le même exemple sépare les réseaux d'exposants à toute profondeur.
La table de mots est la famille des six générateurs du sous-groupe.
La seule étiquette non nulle est celle du couple ([x,y],1).
-/

namespace XG.MW.Bad
noncomputable section

abbrev Words := FreeGroup (Fin 6)
def ev : Words →* Ambient := FreeGroup.lift generators
def liftH : Words →* H := FreeGroup.lift fun i => ⟨generators i, generator_mem i⟩

theorem ev_comp : H.subtype.comp liftH = ev := by
  apply FreeGroup.ext_hom
  intro i
  simp [ev, liftH]

theorem score_comp : chi.comp liftH = score label := by
  apply FreeGroup.ext_hom
  intro i
  simp [score, liftH, chi_gens]

theorem liftH_surj : Function.Surjective liftH := by
  have le : H ≤ ev.range := by
    apply (Subgroup.closure_le ev.range).mpr
    rintro z ⟨i,rfl⟩
    exact ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
  intro z
  obtain ⟨v,hv⟩ := le z.property
  rw [← ev_comp] at hv
  exact ⟨v, Subtype.ext hv⟩

theorem score_eq {v w : Words} (e : ev v = ev w) :
    score label v = score label w := by
  rw [← ev_comp] at e
  have h : liftH v = liftH w := Subtype.ext e
  rw [← score_comp, MonoidHom.comp_apply, MonoidHom.comp_apply, h]

theorem exact_score (v : Words) (h : ev v = 1) : score label v = 1 :=
  (score_eq (h.trans (map_one ev).symm)).trans (map_one _)

theorem detected (N : ℕ) :
    ∃ v, ev v ∈ gamma Ambient N ∧ score label v ≠ 1 := by
  obtain ⟨v,hv⟩ := liftH_surj ⟨_, w_mem N⟩
  refine ⟨v, ?_, ?_⟩
  · rw [← ev_comp, MonoidHom.comp_apply, hv]
    exact w_deep N
  · rw [← score_comp, MonoidHom.comp_apply, hv]
    exact chi_w_ne N

/-- Échec de la conclusion de relèvement dès la profondeur cible deux,
même en demandant une entrée profonde dans la série centrale. -/
theorem no_lift (N : ℕ) :
    ∃ v, ev v ∈ gamma Ambient N ∧ ¬ ∃ u, deep 2 u ∧ ev u = ev v := by
  obtain ⟨v,hv,hs⟩ := detected N
  refine ⟨v,hv,?_⟩
  rintro ⟨u,hu,he⟩
  exact hs ((score_eq he).symm.trans (delta2_zero (score label) ((delta_deep (by decide)).mpr hu)))

/-- Test linéaire binaire sur le réseau des relations exactes. -/
theorem exact_counts {z : Fin 6 → ℤ} (hz : z ∈ lattice (fun v => ev v = 1)) :
    ∑ i, z i • label i = 0 := by
  rcases hz with ⟨v,hv,rfl⟩
  rw [← score_counts, exact_score v hv]
  rfl

theorem strict_lattices (N : ℕ) :
    lattice (fun v => ev v = 1) ⊂ lattice (fun v => ev v ∈ gamma Ambient N) := by
  constructor
  · rintro z ⟨v,hv,rfl⟩
    exact ⟨v, show ev v ∈ gamma Ambient N by rw [hv]; exact (gamma Ambient N).one_mem, rfl⟩
  · intro h
    obtain ⟨v,hv,hs⟩ := detected N
    have e := exact_counts (h ⟨v,hv,rfl⟩)
    rw [← score_counts] at e
    exact hs (congrArg Multiplicative.ofAdd e)

/-- Les deux coordonnées satisfont séparément les tests de profondeur
de la formulation par puissances d'augmentation. -/
theorem coordinate_failure {N : ℕ} (hN : 0 < N) :
    ∃ v, deep N (ev v).1 ∧ deep N (ev v).2 ∧
      ¬ ∃ u, deep 2 u ∧ (ev u).1 = (ev v).1 ∧ (ev u).2 = (ev v).2 := by
  obtain ⟨v,hv,hs⟩ := no_lift N
  refine ⟨v, (delta_deep hN).mp (gamma_le_delta F N (gamma_map (MonoidHom.fst F F) hv)),
    (delta_deep hN).mp (gamma_le_delta F N (gamma_map (MonoidHom.snd F F) hv)), ?_⟩
  rintro ⟨u,hu,h₁,h₂⟩
  exact hs ⟨u,hu,Prod.ext h₁ h₂⟩

end
end XG.MW.Bad

