import ConeCubePatch

/-! Extension simultanée de la correction locale à toutes les faces nécessaires
du squelette et aux simplexes de taille r extérieurs au bloc. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} [NeZero k] {q : Table k m n} {M : Finset (Fin k)} {r b : ℕ}
variable {C : Correction q M b} {δ : Board q}

structure Residual (r : ℕ) (δ : Board q) : Prop where
  coh : Coherent id (Small r) δ
  ker : ∀ U, Small r U → δ U ∈ K q U (Fin k)

namespace Cube
variable {t : ℕ} {p a : Pair k} {f : Data q}

omit [NeZero k] in
theorem preset_mem (hδ : Residual r δ) (hp : Good M r p) (inside : p.1 ⊆ M) :
    pull q (Prod.fst : World k → Fin k) (δ p.1) ∈ A q p.1 M (World k) :=
  pull_A _ (K_A inside (hδ.ker _ (hp.req.small inside)))

omit [NeZero k] in
theorem preset_big (hδ : Residual r δ) (hp : Good M r p) (inside : p.1 ⊆ M) :
    pull q (Prod.fst : World k → Fin k) (δ p.1) ∈ A q M M (World k) :=
  A_mono inside (Finset.Subset.refl _) (preset_mem hδ hp inside)

theorem preset_valid (C : Correction q M b) (hδ : Residual r δ)
    (hp : Good M r p) (inside : p.1 ⊆ M) : Valid C δ p (preset C δ p) := by
  have K := preset_mem hδ hp inside
  have H := preset_big hδ hp inside
  refine ⟨⟨C.axes _ _ _ _ inside K ?_, C.weight _ _ H⟩, ?_, fun _ => rfl, ?_⟩
  · intro i hi x
    simp [time,hi]
  · intro i hi Y _ f hf
    unfold preset
    rw [C.natural _ _ _ H, map_one]
    exact C.vanish _ _ (pull_A _ H) i (hp.off i hi)
      (fun y => (time_eq (i := i) (hf y).1).trans (hf y).2)
  · intro outside
    obtain ⟨i,hi⟩ := hp.req.1
    exact (Finset.disjoint_left.mp outside hi (inside hi)).elim

theorem pure_inside (u : Partial C δ r t f) (hδ : Residual r δ)
    (hp : Good M r p) (inside : p.1 ⊆ M) : ∃ z, Adjoins C δ r t f p z := by
  refine ⟨_, preset_valid C hδ hp inside, ?_⟩
  intro a ha sa d
  have ia : a.1 ⊆ M := Finset.Subset.trans sa.1 inside
  rw [(u.val a ha d).inside ia]
  have agree : Agree (mask a) (pull q Prod.fst (δ a.1)) (pull q Prod.fst (δ p.1)) :=
    (hδ.coh (ha.req.small ia) (hp.req.small inside) sa.1).reindex
      (F := mask a) Prod.fst (fun _ hw => hw.1)
  exact agree.apply_C C (preset_big hδ ha ia) (preset_big hδ hp inside)
    (t := time a) (u := time p)
    (fun _ _ hw => (time_eq hw).trans (time_eq (mask_mono sa hw)).symm)

theorem pure_outside (u : Partial C δ r t f)
    (inside : ¬p.1 ⊆ M) (outside : Disjoint p.1 M) :
    ∃ z, Adjoins C δ r t f p z := by
  refine ⟨1, ⟨Subgroup.one_mem _, fun _ _ => Agree.refl _,
    fun h => (inside h).elim, fun _ => rfl⟩, ?_⟩
  intro a ha sa d
  exact Agree.of_eq ((u.val a ha d).outside (Disjoint.mono_left sa.1 outside))

theorem adjoin (u : Partial C δ r t f) (hδ : Residual r δ)
    (hp : Good M r p) (e : size p = t+1) : ∃ z, Adjoins C δ r t f p z := by
  by_cases inside : p.1 ⊆ M
  · exact pure_inside u hδ hp inside
  by_cases outside : Disjoint p.1 M
  · exact pure_outside u inside outside
  exact mixed u hp e inside outside

theorem construct (C : Correction q M b) (hδ : Residual r δ) (t : ℕ) :
    ∃ f, Partial C δ r t f := by
  classical
  induction t with
  | zero =>
    have bad (p) (hp : Good M r p) (hs : size p ≤ 0) : False := by
      have h := Finset.card_pos.mpr hp.req.1
      unfold size at hs
      omega
    exact ⟨fun _ => 1, fun p hp d => (bad p hp d).elim,
      fun _ p _ hp _ d => (bad p hp d).elim⟩
  | succ t ih =>
    obtain ⟨f,u⟩ := ih
    let B (p : Pair k) := Good M r p ∧ size p = t+1
    let g (p : Pair k) := if hp : B p then (adjoin u hδ hp.1 hp.2).choose else f p
    have old {a : Pair k} (sa : size a ≤ t) : g a = f a := by
      unfold g
      split
      · rename_i h
        have := h.2
        omega
      · rfl
    have new {a : Pair k} (ha : Good M r a) (sa : size a = t+1) :
        Adjoins C δ r t f a (g a) := by
      unfold g
      rw [dite_eq_left (show B a from ⟨ha,sa⟩)]
      exact (adjoin u hδ ha sa).choose_spec
    refine ⟨g, ?_, ?_⟩
    · intro p hp sp
      rcases Nat.eq_or_lt_of_le sp with e | e
      · exact (new hp e).1
      · rw [old (by omega)]
        exact u.val _ hp (by omega)
    · intro a p ha hp s sp
      rcases Nat.eq_or_lt_of_le sp with e | e
      · by_cases eq : a = p
        · subst a
          exact Agree.refl _
        · have d : size a ≤ t := by
            by_contra h
            exact eq (size_eq s (by omega))
          rw [old d]
          exact (new hp e).2 _ ha s d
      · have d := size_mono s
        rw [old (a := a) (by omega),old (a := p) (by omega)]
        exact u.cmp a p ha hp s (by omega)

theorem pull_preset (C : Correction q M b) (hδ : Residual r δ) (hp : Good M r p)
    (h : p.1 ⊆ M) : pull q (floor k) (preset C δ p) = C.C start (δ p.1) := by
  unfold preset
  rw [C.natural _ _ _ (preset_big hδ hp h), time_floor, pull_comp,
      show Prod.fst ∘ floor k = id from rfl, pull_id]

end Cube

open Cube

/-- Théorème du §7. Les valeurs sont des mots dans les tableaux complets, et
l'accord sur les parties requises est strict pour toute réindexation. -/
theorem extend_correction (C : Correction q M b) (hδ : Residual r δ) :
    ∃ β : Board q, Extended C r δ β := by
  obtain ⟨f,u⟩ := construct C hδ (k+k)
  let β (U : Finset (Fin k)) := pull q (Cube.floor k) (f (minimal M U))
  refine ⟨β, ?_, ?_, ?_, ?_⟩
  · intro U hU
    have hu := pull_level (Cube.floor k) (u.val _ (minimal_good hU) (size_bound _)).lv
    have h : (minimal M U).1 ∪ (minimal M U).2 ⊆ U :=
      Finset.union_subset (Finset.Subset.refl _) Finset.sdiff_subset
    exact level_mono h (le_refl _) hu
  · intro U V hU hV s
    exact (u.cmp _ _ (minimal_good hU) (minimal_good hV) (minimal_mono s) (size_bound _)).reindex
      (F := Over U) (Cube.floor k) (fun _ hw => minimal_mask hw)
  · intro U hU h
    have hp := minimal_good hU
    unfold β
    rw [(u.val _ hp (size_bound _)).inside h, pull_preset C hδ hp h]
    rfl
  · intro U hU d
    unfold β
    rw [(u.val _ (minimal_good hU) (size_bound _)).outside d, map_one]

#print axioms XG.Grid.extend_correction

end
end XG.Grid
