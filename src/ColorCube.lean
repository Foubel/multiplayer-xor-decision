import ColorEval

/-! Ordered multiplicative cubical differences. We never commute two
factors. All congruences are relative to the ambient subgroup. -/
namespace XG.Col
noncomputable section
variable {G H I Y : Type} [Group G] [Group H] [DecidableEq I]

structure Pair (A K : Subgroup G) (x y : G) : Prop where
  left : x ∈ A
  right : y ∈ A
  gap : x*y⁻¹ ∈ K

variable {A K : Subgroup G} {x y u v : G}

theorem Pair.same (K : Subgroup G) (hx : x ∈ A) : Pair A K x x :=
  ⟨hx,hx,by simp⟩

theorem Pair.trivial (hx : x ∈ A) (hk : x ∈ K) : Pair A K x 1 :=
  ⟨hx,A.one_mem,by simpa using hk⟩

theorem Pair.mul (s : Stable A K) (h : Pair A K x y) (k : Pair A K u v) :
    Pair A K (x*u) (y*v) := by
  refine ⟨A.mul_mem h.left k.left,A.mul_mem h.right k.right,?_⟩
  rw [show x*u*(y*v)⁻¹ = (x*(u*v⁻¹)*x⁻¹)*(x*y⁻¹) by group]
  exact K.mul_mem (s h.left k.gap) h.gap

theorem Pair.inv (s : Stable A K) (h : Pair A K x y) : Pair A K x⁻¹ y⁻¹ := by
  refine ⟨A.inv_mem h.left,A.inv_mem h.right,?_⟩
  rw [show x⁻¹*(y⁻¹)⁻¹ = x⁻¹*(x*y⁻¹)⁻¹*(x⁻¹)⁻¹ by group]
  exact s (A.inv_mem h.left) (K.inv_mem h.gap)

theorem Pair.free (s : Stable A K) {f g : FreeGroup Y →* G}
    (h : ∀ a, Pair A K (f (FreeGroup.of a)) (g (FreeGroup.of a))) (x : FreeGroup Y) :
    Pair A K (f x) (g x) := by
  induction x using FreeGroup.induction_on with
  | one => rw [map_one,map_one]; exact Pair.same _ A.one_mem
  | of a => exact h _
  | inv_of a ih => rw [map_inv,map_inv]; exact Pair.inv s ih
  | mul x y hx hy => rw [map_mul,map_mul]; exact Pair.mul s hx hy

def cube : List I → (Finset I → G) → Finset I → G
  | [], F, Z => F Z
  | i::l, F, Z => cube l F (insert i Z) * (cube l F Z)⁻¹

variable (l : List I) (F : Finset I → G) (Z : Finset I)

theorem cube_map (f : G →* H) (E : Finset I → H) (h : ∀ U, f (F U) = E U) :
    f (cube l F Z) = cube l E Z := by
  induction l generalizing Z <;> simp only [cube,map_mul,map_inv, *]

theorem cube_mem (h : ∀ U, F U ∈ K) : cube l F Z ∈ K := by
  induction l generalizing Z with
  | nil => exact h _
  | cons i l ih => exact K.mul_mem (ih _) (K.inv_mem (ih _))

theorem cube_pair (s : Stable A K) {i : I} (h : ∀ U, Pair A K (F (insert i U)) (F U)) :
    Pair A K (cube l F (insert i Z)) (cube l F Z) := by
  induction l generalizing Z with
  | nil => exact h _
  | cons j l ih =>
    rw [cube,cube,Finset.insert_comm j i]
    exact Pair.mul s (ih _) (Pair.inv s (ih _))

theorem cube_indep (s : Stable A K) {i : I} (hi : i ∈ l)
    (h : ∀ U, Pair A K (F (insert i U)) (F U)) : cube l F Z ∈ K := by
  induction l generalizing Z with
  | nil => simp at hi
  | cons j l ih =>
    rcases List.mem_cons.mp hi with rfl | hi
    · exact (cube_pair l F Z s h).gap
    · exact K.mul_mem (ih _ hi) (K.inv_mem (ih _ hi))

theorem cube_lower (h : ∀ U, U ⊆ Z ∪ l.toFinset → F U ∈ K) : cube l F Z ∈ K := by
  induction l generalizing Z with
  | nil => exact h _ Finset.subset_union_left
  | cons i l ih =>
    rw [cube]
    rw [List.toFinset_cons,Finset.union_insert] at h
    apply K.mul_mem
    · apply ih
      rwa [Finset.insert_union]
    · apply K.inv_mem
      exact ih _ (fun U hu => h _ (hu.trans (Finset.subset_insert _ _)))

theorem cube_peak (s : Stable A K) (hx : x ∈ A) (nd : l.Nodup)
    (dis : ∀ i ∈ l, i ∉ Z)
    (h : ∀ U, U ⊆ Z ∪ l.toFinset → U ≠ Z ∪ l.toFinset → F U ∈ K)
    (top : F (Z ∪ l.toFinset) * x⁻¹ ∈ K) :
    cube l F Z * x⁻¹ ∈ K := by
  induction l generalizing Z with
  | nil => simpa [cube] using top
  | cons i l ih =>
    rw [List.toFinset_cons,Finset.union_insert] at h top
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp nd
    have low : cube l F Z ∈ K := by
      apply cube_lower
      intro U hu
      refine h _ (hu.trans (Finset.subset_insert _ _)) ?_
      intro he
      have hh := hu (show i ∈ U by rw [he]; simp)
      simp [dis i (by simp),hi] at hh
    have high : cube l F (insert i Z) * x⁻¹ ∈ K := by
      apply ih _ hl
      · intro j hj
        have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [hji,dis j (List.mem_cons_of_mem _ hj)]
      · rwa [Finset.insert_union]
      · rwa [Finset.insert_union]
    rw [cube, show ∀ y a : G, y*a⁻¹*x⁻¹ = y*x⁻¹*(x*a⁻¹*x⁻¹) from by intros; group]
    exact K.mul_mem high (s hx (K.inv_mem low))

end
end XG.Col
