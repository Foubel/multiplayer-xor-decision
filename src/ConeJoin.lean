import ConeTable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! Les noyaux de changement de bloc sont engendrés par les images des
noyaux de lecture, sans supposer la surjectivité sur les questions inutilisées. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} (q : Table k m n) {M P : Finset (Fin k)} {i : Fin k}

instance R_normal (i : Fin k) : (R q i).Normal := by unfold R; infer_instance
instance N_normal (M : Finset (Fin k)) (i : Fin k) : (N q M i).Normal := by
  unfold N
  infer_instance

/-- Une lecture commune donne des images égales dans le quotient du bloc. -/
theorem proj_of_read (hi : i ∈ M) {x y : FreeGroup (Fin m)}
    (e : FreeGroup.map (q i) x = FreeGroup.map (q i) y) : proj q M x = proj q M y := by
  classical
  let v (b : Fin n) : W q M :=
    if h : ∃ a, q i a = b then FreeGroup.of (bar q M h.choose) else 1
  have eq : (FreeGroup.lift v).comp (FreeGroup.map (q i)) = proj q M := by
    apply FreeGroup.ext_hom
    intro a
    have h : ∃ z, q i z = q i a := ⟨a,rfl⟩
    rw [MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
        show v (q i a) = _ from dite_eq_left h, proj, FreeGroup.map.of]
    exact congrArg FreeGroup.of (bar_eq.mpr (.step i hi h.choose_spec))
  rw [← eq, MonoidHom.comp_apply, e, MonoidHom.comp_apply]

theorem img_le (h : M ⊆ P) (hi : i ∈ P) :
    (R q i).map (proj q M) ≤ (toW q h).ker := by
  rintro _ ⟨x,hx,rfl⟩
  rw [MonoidHom.mem_ker, toW_proj]
  exact (proj_of_read q hi (y := 1) (hx.trans (map_one _).symm)).trans (map_one _)

/-- Propriété universelle du quotient considéré. -/
theorem toW_ker_le (h : M ⊆ P) (H : Subgroup (W q M)) [H.Normal]
    (hH : ∀ i ∈ P, i ∉ M → (R q i).map (proj q M) ≤ H) :
    (toW q h).ker ≤ H := by
  let φ := QuotientGroup.mk' H
  let f (a : Fin m) := φ (FreeGroup.of (bar q M a))
  have respects : ∀ a b, Joined q P a b → f a = f b := by
    intro a b r
    induction r with
    | refl => rfl
    | @step a b i hi e =>
      by_cases hm : i ∈ M
      · unfold f
        rw [bar_eq.mpr (Joined.step i hm e)]
      · let w := FreeGroup.of a * (FreeGroup.of b)⁻¹
        have hw : w ∈ R q i := by
          unfold R w
          rw [MonoidHom.mem_ker, map_mul, map_inv, FreeGroup.map.of, FreeGroup.map.of,
              e, mul_inv_cancel]
        have hv : φ (proj q M w) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (hH i hi hm ⟨w, hw, rfl⟩)
        unfold w proj at hv
        rw [map_mul, map_inv, FreeGroup.map.of, FreeGroup.map.of, map_mul, map_inv,
            mul_inv_eq_one] at hv
        exact hv
    | symm _ ih => exact ih.symm
    | trans _ _ hx hy => exact hx.trans hy
  let g : Q q P → W q M ⧸ H := Quotient.lift f respects
  have eq : (FreeGroup.lift g).comp (toW q h) = φ := by
    apply FreeGroup.ext_hom
    intro a
    obtain ⟨b,rfl⟩ := bar_surj q M a
    rw [MonoidHom.comp_apply, toW, FreeGroup.map.of, FreeGroup.lift_apply_of]
    rfl
  intro x hx
  apply (QuotientGroup.eq_one_iff x).mp
  change φ x = 1
  rw [← eq, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]

theorem R_image (M : Finset (Fin k)) (i : Fin k) :
    (R q i).map (proj q M) = N q M i := by
  refine le_antisymm (img_le q (Finset.subset_insert i M) (Finset.mem_insert_self _ _)) ?_
  let inst : ((R q i).map (proj q M)).Normal :=
    (R_normal q i).map _ (proj_surj q M)
  apply toW_ker_le q (Finset.subset_insert i M)
  intro j hj nj
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact le_rfl
  · exact (nj hj).elim

theorem lift_N {w : W q M} (h : w ∈ N q M i) :
    ∃ v, v ∈ R q i ∧ proj q M v = w := by
  rwa [← R_image, Subgroup.mem_map] at h

theorem N_sup (M J : Finset (Fin k)) :
    (⨆ i ∈ J, N q M i) = (toW q (show M ⊆ M ∪ J from Finset.subset_union_left)).ker := by
  apply le_antisymm
  · refine iSup_le (fun i => iSup_le (fun hi => ?_))
    rw [← R_image]
    exact img_le q _ (Finset.mem_union.mpr (Or.inr hi))
  · apply toW_ker_le
    intro i hi ni
    have hj := (Finset.mem_union.mp hi).resolve_left ni
    rw [R_image]
    exact le_iSup_of_le i (le_iSup_of_le hj le_rfl)

/-- Relèvement profond d'une lecture par section sur les lettres effectivement utilisées. -/
theorem lift_read (i : Fin k) (s : ℕ) {x : FreeGroup (Fin m)}
    (hx : FreeGroup.map (q i) x ∈ delta (FreeGroup (Fin n)) s) :
    ∃ y : FreeGroup (Fin m), y ∈ delta (FreeGroup (Fin m)) s ∧
      FreeGroup.map (q i) y = FreeGroup.map (q i) x := by
  classical
  let v (b : Fin n) : FreeGroup (Fin m) :=
    if h : ∃ a, q i a = b then FreeGroup.of h.choose else 1
  have eq : ((FreeGroup.map (q i)).comp (FreeGroup.lift v)).comp (FreeGroup.map (q i)) =
      FreeGroup.map (q i) := by
    apply FreeGroup.ext_hom
    intro a
    have h : ∃ z, q i z = q i a := ⟨a,rfl⟩
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of,
        show v (q i a) = _ from dite_eq_left h, FreeGroup.map.of, h.choose_spec]
  exact ⟨_, delta_map (FreeGroup.lift v) hx, DFunLike.congr_fun eq x⟩

end
end XG.Grid
