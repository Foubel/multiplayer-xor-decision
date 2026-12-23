import ConeJoin
import ConeKernel

/-! Arêtes de tableaux à profondeur conservée, dans les classes du bloc. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} (q : Table k m n) {T : Finset (Fin k)} {X Y : Type}

def vertex (x : X) := eval q (fun _ => x)

@[simp] theorem vertex_const (x : X) (w) : vertex q x (const q X w) = w :=
  eval_const _ _ _

theorem vertex_pull (x : X) (f : X → Y) (w) :
    vertex q x (pull q f w) = vertex q (f x) w := eval_pull q _ _ _

theorem all_one {H : Type} [Group H] (x : H) : x ∈ delta H 1 := by
  rw [mem_delta, fil_one]
  exact diff_mem _

def segment {i : Fin k} {a b : Fin m} (h : q i a = q i b) : Cell q Bool where
  val u := if u i then b else a
  read j u v e := by
    by_cases ji : i = j
    · subst j
      split <;> split <;> simp only [h]
    · rw [e i ji]

theorem edge_joined {a b} (r : Joined q T a b) :
    ∃ z : G q Bool, z ∈ axis q T Bool ∧ vertex q false z = FreeGroup.of a ∧
      vertex q true z = FreeGroup.of b := by
  induction r with
  | refl a =>
    exact ⟨_, const_axis q T Bool (FreeGroup.of a), vertex_const q false _, vertex_const q true _⟩
  | @step a b i hi e =>
    have hs : (segment q e).Uses T := by
      intro u v h
      simp only [segment, h i hi]
    refine ⟨FreeGroup.of (segment q e), ⟨FreeGroup.of ⟨_,hs⟩, FreeGroup.map.of⟩, ?_, ?_⟩
    · unfold vertex eval
      rw [FreeGroup.map.of]
      rfl
    · unfold vertex eval
      rw [FreeGroup.map.of]
      rfl
  | symm _ ih =>
    obtain ⟨z,hz,h₀,h₁⟩ := ih
    refine ⟨_,pull_axis Bool.not hz, ?_, ?_⟩
    · exact (vertex_pull q _ _ _).trans h₁
    · exact (vertex_pull q _ _ _).trans h₀
  | @trans a b c _ _ ih jh =>
    obtain ⟨z,hz,h₀,h₁⟩ := ih
    obtain ⟨w,hw,g₀,g₁⟩ := jh
    refine ⟨z * (const q Bool (FreeGroup.of b))⁻¹ * w, ?_, ?_, ?_⟩
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hz
        (Subgroup.inv_mem _ (const_axis q T Bool _))) hw
    · rw [map_mul, map_mul, map_inv, vertex_const, h₀, g₀, inv_mul_cancel_right]
    · rw [map_mul, map_mul, map_inv, vertex_const, h₁, g₁, mul_inv_cancel, one_mul]

theorem edge_hom (T : Finset (Fin k)) :
    ∃ F : FreeGroup (Fin m) →* G q Bool, ∀ x, F x ∈ axis q T Bool ∧
      vertex q false (F x) = x ∧ vertex q true (F x) = refW q T (proj q T x) := by
  have E (a : Fin m) := edge_joined q
    (bar_eq.mp (bar_ref q T (bar q T a)).symm)
  let f (a : Fin m) : axis q T Bool := ⟨(E a).choose, (E a).choose_spec.1⟩
  let F := (axis q T Bool).subtype.comp (FreeGroup.lift f)
  have f₀ : (vertex q false).comp F = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro a
    unfold F
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    exact (E a).choose_spec.2.1
  have f₁ : (vertex q true).comp F = (refW q T).comp (proj q T) := by
    apply FreeGroup.ext_hom
    intro a
    unfold F
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of,
        MonoidHom.comp_apply, refW, proj, FreeGroup.map.of, FreeGroup.map.of]
    exact (E a).choose_spec.2.2
  exact ⟨F, fun x => ⟨(FreeGroup.lift f x).2,
    DFunLike.congr_fun f₀ x, DFunLike.congr_fun f₁ x⟩⟩

theorem edge {s : ℕ} {x y : FreeGroup (Fin m)}
    (hx : x ∈ delta (FreeGroup (Fin m)) s) (hy : y ∈ delta (FreeGroup (Fin m)) s)
    (e : proj q T x = proj q T y) :
    ∃ z : G q Bool, z ∈ axis q T Bool ∧ z ∈ delta (G q Bool) s ∧
      vertex q false z = x ∧ vertex q true z = y := by
  obtain ⟨F,hF⟩ := edge_hom q T
  refine ⟨F x * (F y)⁻¹ * const q Bool y, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hF x).1
      (Subgroup.inv_mem _ (hF y).1)) (const_axis q T Bool _)
  · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (delta_map F hx)
      (Subgroup.inv_mem _ (delta_map F hy))) (delta_map (const q Bool) hy)
  · rw [map_mul, map_mul, map_inv, vertex_const, (hF x).2.1, (hF y).2.1,
        inv_mul_cancel_right]
  · rw [map_mul, map_mul, map_inv, vertex_const, (hF x).2.2, (hF y).2.2,
        e, mul_inv_cancel, one_mul]

theorem edge_R {i : Fin k} {x : FreeGroup (Fin m)} (hx : x ∈ R q i) :
    ∃ z : G q Bool, z ∈ axis q {i} Bool ∧
      eval q (fun _ => false) z = x ∧ eval q (fun _ => true) z = 1 := by
  have e := proj_of_read q (Finset.mem_singleton_self i) (x := x) (y := 1)
    (hx.trans (map_one _).symm)
  obtain ⟨z, hz, _, h₀, h₁⟩ := edge q (all_one _) (all_one _) e
  exact ⟨z,hz,h₀,h₁⟩

end
end XG.Grid
