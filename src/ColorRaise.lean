import ColorShift
/-! Proof of the simultaneous gain (7') on an arbitrary free basis with
translation action. -/
namespace XG.Col
noncomputable section
open XG.Aug SemidirectProduct
variable {W I G C : Type} [Group W] [Group G] {N : I → Subgroup W}
  [DecidableEq I] {J : Finset I} {b d j : ℕ}
  (R : Plan N J (fun _ => b) d) (ι : FreeGroup (W × C) →* G)
  {r : W → G} {p : Mark N → G}

theorem face_peak (hr : Translate ι r) (hp : Above ι r p)
    {g : FreeGroup (W × C)} (hg : g ∈ delta (FreeGroup (W × C)) j) :
    R.face r p (seeds ι) J g * (ι g)⁻¹ ∈ (delta (FreeGroup (W × C)) (j+1)).map ι := by
  obtain ⟨B,hB,h⟩ := lift_face ι r R hr hp J
  have hh : ∀ y, diff (B (FreeGroup.of y)) -
      diff ((MonoidHom.id _) (FreeGroup.of y)) ∈ fil (FreeGroup (W × C)) 2 := by
    rintro ⟨w,c⟩
    simpa only [slope,R.corner_top,linear_atom,MonoidHom.id_apply] using h (w,c)
  refine ⟨_, Jet.same_linear hg B _ hh, ?_⟩
  rw [map_mul,map_inv,← hB]
  rfl

theorem face_small (hr : Translate ι r) (hp : Above ι r p) (hd : 1 ≤ d)
    {Z : Finset I} {i : I} (hn : (N i).Normal) (hi : i ∈ J) (hz : i ∉ Z)
    {g : FreeGroup (W × C)} (hg : g ∈ delta (FreeGroup (W × C)) j)
    (he : inl g ∈ delta (Jet.Extension (N i) C) (1+j*d)) :
    R.face r p (seeds ι) Z g ∈ (delta (FreeGroup (W × C)) (j+1)).map ι := by
  obtain ⟨B,hB,h⟩ := lift_face ι r R hr hp Z
  have hh := Jet.raise (N i) (slope R Z) B h hd (fun w c => R.corner_van hi hz w (linear W c)) hg he
  exact ⟨_,hh,DFunLike.congr_fun hB _⟩

theorem stable_image {Z : Type} [Group Z] (e : Z →* G) (s : ℕ) :
    Stable e.range ((delta Z s).map e) := by
  rintro _ _ ⟨u,rfl⟩ ⟨v,hv,rfl⟩
  exact ⟨u*v*u⁻¹, Subgroup.Normal.conj_mem inferInstance _ hv _, by rw [map_mul,map_mul,map_inv]⟩

theorem op_raise (hr : Translate ι r) (hp : Above ι r p)
    (hn : ∀ i ∈ J, (N i).Normal) (hd : 1 ≤ d)
    {g : FreeGroup (W × C)} (hg : g ∈ delta (FreeGroup (W × C)) j)
    (he : ∀ i ∈ J, inl g ∈ delta (Jet.Extension (N i) C) (1+j*d)) :
    R.op r p (seeds ι) g * (ι g)⁻¹ ∈ (delta (FreeGroup (W × C)) (j+1)).map ι := by
  refine cube_peak J.toList (fun Z => R.face r p (seeds ι) Z g) ∅
    (stable_image ι _) ⟨g,rfl⟩ J.nodup_toList (by simp) ?_ ?_
  · simp only [Finset.toList_toFinset,Finset.empty_union]
    intro Z hZ hne
    obtain ⟨i,hi,hz⟩ := Finset.not_subset.mp (show ¬J ⊆ Z from fun h => hne (Finset.Subset.antisymm hZ h))
    exact face_small R ι hr hp hd (hn i hi) hi hz hg (he i hi)
  · simpa only [Finset.toList_toFinset,Finset.empty_union] using face_peak R ι hr hp hg

end
end XG.Col
#print axioms XG.Col.op_raise
