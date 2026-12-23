import ColorCorner

/-! From the coloured plan to a group-valued operation. No parameters
are chosen after fixing the input letter family. -/
namespace XG.Col
noncomputable section
open XG.Aug
variable {W I G H C : Type} [Group W] [Group G] [Group H] [DecidableEq I]
  {N : I → Subgroup W} {J : Finset I} {b d : ℕ}

theorem self_stable (K : Subgroup G) : Stable K K :=
  fun hp hx => K.mul_mem (K.mul_mem hp hx) (K.inv_mem hp)

theorem free_mem (K : Subgroup G) {f : FreeGroup C →* G} (h : ∀ c, f (FreeGroup.of c) ∈ K)
    (g : FreeGroup C) : f g ∈ K := Jet.on_free (K.comap f) h g

namespace Plan
variable (R : Plan N J (fun _ => b) d) (r : W → G) (p : Mark N → G) (x : C → G)

/-- The vertex B_Z in the short proof. -/
def face (Z : Finset I) : FreeGroup (W × C) →* G :=
  FreeGroup.lift fun a => Form.eval r p (R.corner Z a.1) (x a.2)

theorem face_of (Z : Finset I) (w : W) (c : C) :
    R.face r p x Z (FreeGroup.of (w,c)) = Form.eval r p (R.corner Z w) (x c) :=
  FreeGroup.lift_apply_of

theorem face_mem {A K : Subgroup G} (s : Stable A K) (hr : ∀ w, r w ∈ A)
    (hp : ∀ v, p v ∈ A) (hx : ∀ c, x c ∈ K) (Z : Finset I) (g : FreeGroup (W × C)) :
    R.face r p x Z g ∈ K := by
  refine free_mem K ?_ g
  rintro ⟨w,c⟩
  rw [face_of]
  exact Form.eval_mem _ _ s hr hp _ (hx _)

variable (L : Tower G) (i : I) (l : ℕ)
theorem block_pair (hr : ∀ w, r w ∈ L.level 0) (hp : ∀ v, p v ∈ L.level 0)
    (hm : ∀ v, v.i = i → p v ∈ L.level 1)
    (Z : Finset I) (w : W) (a : G) (ha : a ∈ L.level l) (t : List (Finset I)) :
    Pair (L.level 0) (L.level (l+b))
      (Form.eval r p (R.block (insert i Z) w t) a) (Form.eval r p (R.block Z w t) a) := by
  induction t with
  | nil => exact Pair.same _ (Subgroup.one_mem _)
  | cons B t ih =>
    rw [block,block,Form.eval,Form.eval]
    refine Pair.mul (L.stable _) ?_ ih
    have e : Form.eval r p (R.term B w) a ∈ L.level 0 :=
      Form.eval_mem r p (L.stable 0) hr hp _ (L.ambient _ ha)
    by_cases h : B ⊆ Z
    · have h' := h.trans (Finset.subset_insert i _)
      rw [ite_eq_left h,ite_eq_left h']
      exact Pair.same _ e
    rw [ite_eq_right h]
    by_cases h' : B ⊆ insert i Z
    · have hi : i ∈ B := by
        by_contra hn
        exact h ((Finset.subset_insert_iff_of_notMem hn).mp h')
      rw [ite_eq_left h']
      exact Pair.trivial e (Form.eval_grade r p L i hr hp hm _ (R.term_grade B w hi) ha)
    rw [ite_eq_right h']
    exact Pair.same _ (Subgroup.one_mem _)

theorem face_pair (hr : ∀ w, r w ∈ L.level 0) (hp : ∀ v, p v ∈ L.level 0)
    (hm : ∀ v, v.i = i → p v ∈ L.level 1) (hx : ∀ c, x c ∈ L.level l)
    (Z : Finset I) (g : FreeGroup (W × C)) :
    Pair (L.level 0) (L.level (l+b)) (R.face r p x (insert i Z) g) (R.face r p x Z g) := by
  refine Pair.free (L.stable _) ?_ g
  rintro ⟨w,c⟩
  rw [face_of,face_of]
  exact R.block_pair r p L i l hr hp hm Z w _ (hx c) _

def op (g : FreeGroup (W × C)) : G :=
  cube J.toList (fun Z => R.face r p x Z g) ∅

theorem op_grade (hi : i ∈ J) (hr : ∀ w, r w ∈ L.level 0)
    (hp : ∀ v, p v ∈ L.level 0) (hm : ∀ v, v.i = i → p v ∈ L.level 1)
    (hx : ∀ c, x c ∈ L.level l) (g : FreeGroup (W × C)) :
    R.op r p x g ∈ L.level (l+b) :=
  cube_indep J.toList _ ∅ (L.stable _) (Finset.mem_toList.mpr hi)
    (fun Z => R.face_pair r p x L i l hr hp hm hx Z g)

theorem op_mem {K : Subgroup G} (hr : ∀ w, r w ∈ K)
    (hp : ∀ v, p v ∈ K) (hx : ∀ c, x c ∈ K) (g : FreeGroup (W × C)) :
    R.op r p x g ∈ K :=
  cube_mem _ _ _ (fun Z => R.face_mem r p x (self_stable _) hr hp hx Z g)

theorem op_one : R.op r p x 1 = 1 := by
  apply Subgroup.mem_bot.mp
  exact cube_mem _ _ _ (fun Z => by simp)

end Plan
end
end XG.Col
