import GridHub

/-! The simultaneous operation, extended by one outside the relevant
kernel. Its components in different dimensions are not chosen separately. -/
namespace XG.Grid.Multi
noncomputable section
open XG.Col
variable {k m n : ℕ} (q : Table k m n) {T M : Finset (Fin k)} {X Y : Type}
  [Nonempty X] [Nonempty Y] (hM : 3 ≤ M.card) (b : ℕ)

open Classical in
def operate (t : Fin k → X → Bool) (z : G q X) : G q X :=
  if hz : z ∈ A q M M X then
    cube (J hM).toList (fun Z => hub q hM b t Z ⟨z,hz⟩) ∅
  else 1

theorem operate_hub (t : Fin k → X → Bool) {z : G q X} (hz : z ∈ A q M M X) :
    operate q hM b t z = cube (J hM).toList (fun Z => hub q hM b t Z ⟨z,hz⟩) ∅ := by
  simp [operate,hz]

theorem operate_incl (h : T ⊆ M) (t : Fin k → X → Bool) (g : FreeGroup (Index q T M X)) :
    operate q hM b t (incl q h X g) =
      (plan q hM b).op (refAt q X) (param q t) (seeds (incl q h X)) g := by
  rw [operate_hub _ _ _ _ (A_mono h (Finset.Subset.refl _) (incl_mem q h g)),Plan.op]
  apply congrArg (fun F => cube (J hM).toList F ∅)
  funext Z
  exact DFunLike.congr_fun (hub_into q hM b h t Z) g

@[simp] theorem operate_one (t : Fin k → X → Bool) : operate q hM b t 1 = 1 := by
  have e := operate_incl q hM b (Finset.Subset.refl M) t 1
  rwa [map_one, Plan.op_one] at e

theorem operate_pull (f : X → Y) (t : Fin k → Y → Bool) {z : G q Y} (hz : z ∈ A q M M Y) :
    pull q f (operate q hM b t z) = operate q hM b (fun i => t i ∘ f) (pull q f z) := by
  rw [operate_hub _ _ _ _ hz,operate_hub _ _ _ _ (pull_A _ hz)]
  exact cube_map _ _ _ _ _ (fun Z => hub_pull q hM b f t Z ⟨z,hz⟩)

theorem operate_axes (h : T ⊆ M) (t : Fin k → X → Bool) {z : G q X} (hz : z ∈ A q T M X)
    (V : Finset (Fin k)) (ht : ∀ i, i ∉ V → ∀ x, t i x = false) :
    operate q hM b t z ∈ axis q (T ∪ V) X := by
  obtain ⟨g,rfl⟩ := incl_exists q h hz
  rw [operate_incl]
  exact Plan.op_mem _ _ _ _ (fun w => const_axis _ _ _ _)
    (fun v => axis_mono Finset.subset_union_right (param_axis q t V ht v))
    (fun c => axis_mono Finset.subset_union_left (A_axis (incl_mem q h _))) g

theorem operate_weight (t : Fin k → X → Bool) {z : G q X} (hz : z ∈ A q M M X) :
    operate q hM b t z ∈ delta (G q X) (b+1) := by
  obtain ⟨g,rfl⟩ := incl_exists q (Finset.Subset.refl M) hz
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (J_pos hM)
  rw [operate_incl,Nat.add_comm b]
  exact Plan.op_grade _ _ _ _ (Tower.absolute _) i 1 hi
    (fun _ => delta_anti (Nat.zero_le _) (all_one _)) (fun _ => delta_anti (Nat.zero_le _) (all_one _))
    (fun _ _ => all_one _) (fun _ => all_one _) g

theorem operate_vanish (hb : 2 ≤ b) (t : Fin k → X → Bool) {z : G q X} (hz : z ∈ A q M M X)
    (i : Fin k) (hi : i ∉ M) (ht : ∀ x, t i x = true) :
    operate q hM b t z = 1 := by
  obtain ⟨g,rfl⟩ := incl_exists q (Finset.Subset.refl M) hz
  rw [operate_incl]
  have e := (plan q hM b).op_grade (refAt q X) (param q t)
    (seeds (incl q (Finset.Subset.refl M) X)) (Tower.discrete _) i 0 (J_of_outside hM hi)
    (fun _ => Subgroup.mem_top _) (fun _ => Subgroup.mem_top _)
    (fun v hv => by rw [param_one q t hi ht _ hv]; exact Subgroup.one_mem _)
    (fun _ => Subgroup.mem_top _) g
  rw [Nat.zero_add] at e
  cases b with
  | zero => omega
  | succ b =>
    change _ ∈ (delta (⊥ : Subgroup (G q X)) (b+1)).map _ at e
    obtain ⟨y,_,he⟩ := e
    exact he.symm.trans (Subgroup.mem_bot.mp y.property)

theorem operate_protect (hb : 2 ≤ b) {P : Finset (Fin k)} (h : T ⊆ M)
    (hPM : ¬ P ⊆ M) {z : G q X} (hz : z ∈ A q T M X) :
    operate q hM b start z ∈ rel q T P X b := by
  obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp hPM
  have ne : M ≠ Finset.univ := by rintro rfl; simp at ho
  obtain ⟨g,rfl⟩ := incl_exists q h hz
  rw [operate_incl]
  have e := (plan q hM b).op_grade (refAt q X) (param q start)
    (seeds (incl q h X)) (layers q T P X) i 0 (J_of_outside hM ho)
    (fun _ => const_axis _ _ _ _)
    (fun v => by rw [param_zero]; exact const_axis _ _ _ _)
    (fun v hv => by
      change _ ∈ Tower.layer (axis q T X) (A q T P X) 1
      rw [Tower.layer_one]
      exact param_protect _ ne hi v hv)
    (fun _ => A_axis (incl_mem q h _)) g
  rw [Nat.zero_add] at e
  cases b with
  | zero => omega
  | succ b => exact e

end
end XG.Grid.Multi
