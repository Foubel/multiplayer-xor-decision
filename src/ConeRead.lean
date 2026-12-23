import ConeSkeleton

/-! Évaluation finale. On efface à chaque pas le premier sommet encore
présent après i dans l'ordre cyclique. Sa valeur n'est demandée par aucun
axe actif une fois que la lecture i a ramené sa propre coordonnée à i. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {U V : Finset (Fin k)} {r b : ℕ}
variable {v : Vertices k m} {σ : Board q}

def rotate (j : Fin k) : Fin k :=
  ⟨if j.val + 1 < k then j.val + 1 else 0, by split <;> omega⟩

def distance (i j : Fin k) : ℕ :=
  if i.val < j.val then j.val - i.val else k - i.val + j.val

theorem distance_step (i j : Fin k) (h : j ≠ i) :
    distance i j < distance i (rotate j) := by
  unfold distance rotate
  simp only
  split_ifs <;> omega

def coords (i : Fin k) (U : Finset (Fin k)) (j : Fin k) : Fin k :=
  if j ∈ U.erase i then rotate j else i

theorem coords_sub (i : Fin k) (s : V ⊆ U) {j : Fin k} (h : j ∈ V) :
    coords i V j = coords i U j := by
  simp [coords,h,s h]

theorem Agree.eval_eq [NeZero k] {a b : G q (Fin k)} (h : Agree (Over U) a b)
    (u : Fin k → Fin k) (hu : ∀ j, u j ∈ U) :
    eval q u a = eval q u b := by
  have he := congrArg (eval q id) (h u hu)
  rwa [eval_pull,eval_pull,Function.comp_id] at he

theorem Skeleton.read [NeZero k] (sk : Skeleton r b v σ) (i : Fin k)
    (U : Finset (Fin k)) (h : Small r U) (hi : i ∈ U) (hu : ∀ j, coords i U j ∈ U) :
    eval q (coords i U) (σ U) = v i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ne : (U.erase i).Nonempty
    case neg =>
      have e : coords i U = fun _ => i := by
        funext j
        simp [coords,Finset.not_nonempty_iff_eq_empty.mp ne]
      rw [e]
      exact sk.atV U h i hi
    obtain ⟨y,hy,minimal⟩ := Finset.exists_min_image _ (distance i) ne
    obtain ⟨nyi,yU⟩ := Finset.mem_erase.mp hy
    let V := U.erase y
    have vi : i ∈ V := Finset.mem_erase.mpr ⟨nyi.symm,hi⟩
    have sub : V ⊆ U := Finset.erase_subset _ _
    have hv : Small r V := ⟨⟨i,vi⟩,lt_of_le_of_lt (Finset.card_le_card sub) h.2⟩
    have avoid (j) : coords i U j ∈ V := by
      refine Finset.mem_erase.mpr ⟨?_,hu j⟩
      unfold coords
      split
      · rename_i e
        intro eq
        have hlt := distance_step i j (Finset.mem_erase.mp e).1
        rw [eq] at hlt
        exact (not_lt_of_ge (minimal j e)) hlt
      · exact nyi.symm
    have inside (j) : coords i V j ∈ V := by
      by_cases hj : j ∈ V
      · rw [coords_sub i sub hj]
        exact avoid j
      · simpa [coords,hj] using vi
    have eq := (sk.coh hv h sub).eval_eq (coords i U) avoid
    rw [← eq, ← eval_axis (sk.lv V hv).1 (fun _ hj => coords_sub i sub hj)]
    exact ih V (Finset.erase_ssubset yU) hv vi inside

theorem Skeleton.extract [NeZero k] (sk : Skeleton r b v σ) (hr : k < r) :
    ∃ z ∈ delta (FreeGroup (Fin m)) b, ∀ i, FreeGroup.map (q i) z = FreeGroup.map (q i) (v i) := by
  have hh : Small r (Finset.univ : Finset (Fin k)) :=
    ⟨Finset.univ_nonempty, by simpa using hr⟩
  refine ⟨_, delta_map (eval q rotate) (sk.lv _ hh).2, ?_⟩
  intro i
  have eq (j : Fin k) (hj : j ≠ i) : rotate j = coords i Finset.univ j := by
    simp [coords,hj]
  rw [read_eval eq,sk.read i Finset.univ hh (Finset.mem_univ _)
    (fun _ => Finset.mem_univ _)]

end
end XG.Grid
