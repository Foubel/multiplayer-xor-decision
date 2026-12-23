import ColorRaise
import ConeEdge

/-! Initial and moving parameters. When M contains every index, a
single auxiliary colour is represented by reusing an existing index,
with constant parameter and full colour subgroup. -/
namespace XG.Grid.Multi
noncomputable section
open XG.Col
variable {k m n : ℕ} (q : Table k m n) {T M P : Finset (Fin k)} {X Y : Type}
  (hM : 3 ≤ M.card)

def J : Finset (Fin k) :=
  if M = Finset.univ then {(Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hM)).choose}
  else Mᶜ

theorem card_J : (J hM).card = colors M := by
  by_cases e : M = Finset.univ
  · subst M; simp [J,colors]
  have lt : M.card < Fintype.card (Fin k) :=
    lt_of_le_of_ne (Finset.card_le_univ M) (fun h => e (Finset.eq_univ_of_card _ h))
  rw [Fintype.card_fin] at lt
  simp [J,e,colors,Finset.card_compl,max_eq_right (by omega : 1 ≤ k - M.card)]

theorem J_pos : 1 ≤ (J hM).card := by rw [card_J]; exact le_max_left _ _

theorem J_of_outside {i : Fin k} (h : i ∉ M) : i ∈ J hM := by
  have e : M ≠ Finset.univ := by rintro rfl; simp at h
  simp [J,e,h]

def color (M : Finset (Fin k)) (i : Fin k) : Subgroup (W q M) :=
  if M = Finset.univ then ⊤ else N q M i

theorem color_normal (M : Finset (Fin k)) (i : Fin k) : (color q M i).Normal := by
  unfold color
  split
  · infer_instance
  · exact N_normal q M i

def plan (b : ℕ) : Plan (color q M) (J hM) (fun _ => b) (b*(J hM).card) :=
  uniform _ _ (fun i _ => color_normal q M i) b

abbrev Dot (M : Finset (Fin k)) := Mark (color q M)

theorem edge_exists (v : Dot q M) :
    ∃ z : G q Bool, z ∈ axis q {v.i} Bool ∧ proj q M (vertex q false z) = v.u ∧
      (M ≠ Finset.univ → vertex q false z ∈ R q v.i ∧ vertex q true z = 1) := by
  by_cases e : M = Finset.univ
  · exact ⟨const q Bool (refW q M v.u),const_axis _ _ _ _,by simp,fun ne => (ne e).elim⟩
  have h : v.u ∈ N q M v.i := by simpa [color,e] using v.mem
  obtain ⟨x,hx,he⟩ := lift_N q h
  obtain ⟨z,hz,h0,h1⟩ := edge_R q hx
  exact ⟨z,hz,by rw [vertex,h0,he],fun _ => ⟨by rw [vertex,h0]; exact hx,h1⟩⟩

def track (v : Dot q M) : G q Bool := (edge_exists q v).choose

theorem track_mem (v : Dot q M) : track q v ∈ axis q {v.i} Bool :=
  (edge_exists q v).choose_spec.1

theorem track_bar (v : Dot q M) : proj q M (vertex q false (track q v)) = v.u :=
  (edge_exists q v).choose_spec.2.1

theorem track_ends (v : Dot q M) (e : M ≠ Finset.univ) :
    vertex q false (track q v) ∈ R q v.i ∧ vertex q true (track q v) = 1 :=
  (edge_exists q v).choose_spec.2.2 e

def param (t : Fin k → X → Bool) (v : Dot q M) : G q X :=
  pull q (t v.i) (track q v)

def refAt (X : Type) (w : W q M) := const q X (refW q M w)

theorem param_pull (f : X → Y) (t : Fin k → Y → Bool) (v : Dot q M) :
    pull q f (param q t v) = param q (fun i => t i ∘ f) v := pull_comp _ _ _ _

theorem param_zero (v : Dot q M) :
    param q start v = const q X (vertex q false (track q v)) :=
  pull_at _ _ _ _

theorem param_axis (t : Fin k → X → Bool) (V : Finset (Fin k))
    (ht : ∀ i, i ∉ V → ∀ x, t i x = false) (v : Dot q M) :
    param q t v ∈ axis q V X := by
  by_cases e : v.i ∈ V
  · exact axis_mono (Finset.singleton_subset_iff.mpr e) (pull_axis _ (track_mem q v))
  rw [param,show t v.i = (fun _ => false) from funext (ht v.i e),pull_at]
  exact const_axis _ _ _ _

theorem param_one (t : Fin k → X → Bool) {i : Fin k} (hi : i ∉ M) (ht : ∀ x, t i x = true)
    (v : Dot q M) (hv : v.i = i) : param q t v = 1 := by
  have e : M ≠ Finset.univ := fun h => hi (h.symm ▸ Finset.mem_univ _)
  rw [param, hv,show t i = (fun _ => true) from funext ht,pull_at]
  exact (congrArg (const q X) (track_ends q v e).2).trans (map_one _)

theorem param_protect (e : M ≠ Finset.univ) {i : Fin k} (hi : i ∈ P)
    (v : Dot q M) (hv : v.i = i) : param q start v ∈ A q T P X := by
  rw [param_zero]
  refine mem_A.mpr ⟨const_axis _ _ _ _,fun u => ?_⟩
  rw [eval_const]
  have hw : FreeGroup.map (q v.i) (vertex q false (track q v)) = 1 :=
    (track_ends q v e).1
  exact (proj_of_read q (M := P) (i := v.i) (hv.symm ▸ hi)
    (hw.trans (map_one (FreeGroup.map (q v.i))).symm)).trans (map_one _)

end
end XG.Grid.Multi
