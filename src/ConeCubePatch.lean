import ConeCube

/-! Extension d'une cellule mixte par isolement d'une direction de temps. -/
namespace XG.Grid.Cube
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {M : Finset (Fin k)} {r b t : ℕ}
variable {p a : Pair k} {i j : Fin k}

/-- Remplacer le temps de j, le haut devenant le bas du lemme des boîtes. -/
def update (j : Fin k) (v : World k × Bool) : World k :=
  (v.1.1, Function.update v.1.2 j (!v.2))

def duplicate (j : Fin k) (w : World k) : World k × Bool := (w, !w.2 j)

theorem retract (j : Fin k) : update j ∘ duplicate j = id := by
  funext w
  simp [update,duplicate]

theorem mask_update (hj : j ∈ p.2) (v : World k × Bool) (hv : mask p v.1) :
    mask p (update j v) := by
  refine ⟨hv.1, ?_⟩
  intro i hi
  have ne : i ≠ j := fun e => hi (e ▸ hj)
  simp only [update, Function.update_of_ne ne]
  exact hv.2 i hi

abbrev Label (k : ℕ) := Pair k ⊕ Fin k

def ask (M : Finset (Fin k)) (r t : ℕ) (p : Pair k) (j : Fin k) : Label k → Prop
  | .inl a => Good M r a ∧ a ≤ p ∧ size a ≤ t ∧ j ∈ a.2
  | .inr i => i ∈ p.2 ∧ i ≠ j

def area (p : Pair k) : Label k → World k → Prop
  | .inl a => mask a
  | .inr i => fun w => mask p w ∧ w.2 i = true

def datum (f : Data q) : Label k → G q (World k)
  | .inl a => f a
  | .inr _ => 1

theorem area_update (hj : j ∈ p.2) (l : Label k) (hl : ask M r t p j l)
    (v : World k × Bool) (hv : area p l v.1) : area p l (update j v) := by
  cases l with
  | inl a => exact mask_update hl.2.2.2 v hv
  | inr i =>
    refine ⟨mask_update hj v hv.1, ?_⟩
    simp only [update, Function.update_of_ne hl.2]
    exact hv.2

variable [NeZero k] {C : Correction q M b} {δ : Board q} {f : Data q}

theorem ask_level (u : Partial C δ r t f) (l : Label k) (hl : ask M r t p j l) :
    datum f l ∈ level q (p.1 ∪ p.2) (World k) (b+1) := by
  cases l with
  | inl a =>
    exact level_mono (Finset.union_subset_union hl.2.1.1 hl.2.1.2) (le_refl _)
      (u.val _ hl.1 hl.2.2.1).lv
  | inr => exact Subgroup.one_mem _

theorem ask_top (u : Partial C δ r t f) (l : Label k) (hl : ask M r t p j l) :
    Agree (fun w => area p l w ∧ w.2 j = true) (datum f l) 1 := by
  cases l with
  | inl a => exact (u.val _ hl.1 hl.2.2.1).top _ hl.2.2.2
  | inr => exact Agree.refl _

theorem top_overlap (u : Partial C δ r t f) (ha : Good M r a) (sa : size a ≤ t)
    (i : Fin k) : Agree (fun w => mask a w ∧ w.2 i = true) (f a) 1 := by
  by_cases e : i ∈ a.2
  · exact (u.val a ha sa).top i e
  · intro Y inst g hg
    obtain ⟨y⟩ := inst
    exact (Bool.false_ne_true (((hg y).1.2 i e).symm.trans (hg y).2)).elim

theorem ask_comp (u : Partial C δ r t f) (l : Label k) (hl : ask M r t p j l)
    (l' : Label k) (hl' : ask M r t p j l') :
    Agree (fun w => area p l w ∧ area p l' w) (datum f l) (datum f l') := by
  cases l with
  | inl a =>
    cases l' with
    | inl c => exact u.inter hl.1 hl'.1 hl.2.2.1 hl'.2.2.1
    | inr i =>
      exact (top_overlap u hl.1 hl.2.2.1 i).mono (fun _ h => ⟨h.1,h.2.2⟩)
  | inr i =>
    cases l' with
    | inl c =>
      exact (top_overlap u hl'.1 hl'.2.2.1 i).symm.mono (fun _ h => ⟨h.2,h.1.2⟩)
    | inr => exact Agree.refl _

theorem patch (u : Partial C δ r t f) (p : Pair k) (j : Fin k) (hj : j ∈ p.2) :
    ∃ z ∈ level q (p.1 ∪ p.2) (World k) (b+1),
      (∀ i ∈ p.2, Agree (fun w => mask p w ∧ w.2 i = true) z 1) ∧
      ∀ a : Pair k, Good M r a → a ≤ p → size a ≤ t → j ∈ a.2 → Agree (mask a) (f a) z := by
  classical
  let I := Finset.univ.filter (ask M r t p j)
  have hi (l) : l ∈ I ↔ ask M r t p j l := by simp [I]
  obtain ⟨z,hz,h₀,hv⟩ := boxes_split I (area p) (fun w : World k => w.2 j = true)
    1 (datum f) (Subgroup.one_mem (level q (p.1 ∪ p.2) (World k) (b+1)))
    (fun l h => ask_level u l ((hi _).mp h))
    (fun l h => ask_top u l ((hi _).mp h))
    (fun l h l' h' => ask_comp u l ((hi _).mp h) l' ((hi _).mp h'))
    (update j) (duplicate j) (retract j)
    (by intro w hw; simp [update,hw]) (by intro w hw; simp [duplicate,hw])
    (area p) (fun l h => area_update hj l ((hi _).mp h)) (fun _ _ _ h => h)
  refine ⟨z,hz,?_,?_⟩
  · intro i e
    by_cases ij : i = j
    · subst i
      exact h₀.mono (fun _ h => h.2)
    · exact hv (.inr i) ((hi _).mpr ⟨e,ij⟩)
  · intro a ha s d e
    exact (hv (.inl a) ((hi _).mpr ⟨ha,s,d,e⟩)).symm

def Adjoins (C : Correction q M b) (δ : Board q) (r t : ℕ) (f : Data q)
    (p : Pair k) (z : G q (World k)) : Prop :=
  Valid C δ p z ∧ ∀ a : Pair k, Good M r a → a ≤ p → size a ≤ t → Agree (mask a) (f a) z

/-- Une face qui omet le temps j omet aussi le sommet j. Ajouter le temps j
donne donc encore une cellule strictement antérieure. -/
theorem mixed (u : Partial C δ r t f) (hp : Good M r p) (sp : size p = t+1)
    (hm : ¬p.1 ⊆ M) (ho : ¬Disjoint p.1 M) :
    ∃ z, Adjoins C δ r t f p z := by
  obtain ⟨j,hj,hM⟩ := Finset.not_subset.mp hm
  have jp := hp.cover j hj hM
  obtain ⟨z,hz,hTop,hFace⟩ := patch u p j jp
  refine ⟨z,⟨hz,hTop,fun h => (hm h).elim,fun h => (ho h).elim⟩,?_⟩
  intro a ha sa d
  by_cases ja : j ∈ a.2
  · exact hFace a ha sa d ja
  let c : Pair k := (a.1, insert j a.2)
  have hc : Good M r c := ha.enlarge j hM
  have ac : a ≤ c := ⟨Finset.Subset.refl _, Finset.subset_insert _ _⟩
  have cp : c ≤ p := ⟨sa.1,Finset.insert_subset_iff.mpr ⟨jp,sa.2⟩⟩
  have sc : size c ≤ t := by
    by_contra e
    have eq := size_eq cp (by omega)
    have h : j ∈ c.1 := by rw [eq]; exact hj
    exact ja (ha.cover j h hM)
  exact (u.cmp a c ha hc ac sc).trans
    ((hFace c hc cp sc (Finset.mem_insert_self _ _)).mono (fun _ hw => mask_mono ac hw))

end
end XG.Grid.Cube
