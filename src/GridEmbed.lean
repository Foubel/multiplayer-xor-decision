import GridColors

/-! The free kernel inside the fixed ambient group of cells. -/
namespace XG.Grid.Multi
noncomputable section
open XG.Col
variable {k m n : ℕ} (q : Table k m n) {T M P : Finset (Fin k)} {X Y : Type}
  (h : T ⊆ M)

theorem stable_A (T M : Finset (Fin k)) (X : Type) :
    Stable (axis q T X) (A q T M X) := by
  intro p x hp hx
  refine mem_A.mpr ⟨self_stable _ hp (A_axis hx),fun u => ?_⟩
  rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,(mem_A.mp hx).2 u,mul_one,mul_inv_cancel]

def layers (T M : Finset (Fin k)) (X : Type) : Tower (G q X) :=
  Tower.relative _ _ A_axis (stable_A q T M X)

variable [Nonempty X]

def incl (h : T ⊆ M) (X : Type) [Nonempty X] : FreeGroup (Index q T M X) →* G q X :=
  (A q T M X).subtype.comp (basis q h X).toMonoidHom

theorem incl_of (w : W q M) (c : Fixed q T M X) :
    incl q h X (FreeGroup.of (w,c)) = atom q w c.val :=
  basis_of q h _ _

theorem incl_mem (g : FreeGroup (Index q T M X)) :
    incl q h X g ∈ A q T M X := (basis q h X g).property

theorem incl_exists {z : G q X} (hz : z ∈ A q T M X) :
    ∃ g, incl q h X g = z := by
  obtain ⟨g,e⟩ := (basis q h X).surjective ⟨z,hz⟩
  exact ⟨g, congrArg (fun x : A q T M X => x.val) e⟩

theorem incl_deep {z : G q X} {l : ℕ} (hz : z ∈ rel q T M X l) :
    ∃ g ∈ delta (FreeGroup (Index q T M X)) l, incl q h X g = z := by
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨_, delta_map (basis q h X).symm.toMonoidHom hx, ?_⟩
  change (basis q h X ((basis q h X).symm x)).val = _
  rw [MulEquiv.apply_symm_apply]; rfl

theorem incl_rel {l : ℕ} {x : G q X}
    (hx : x ∈ (delta (FreeGroup (Index q T M X)) l).map (incl q h X)) :
    x ∈ rel q T M X l := by
  obtain ⟨g,hg,rfl⟩ := hx
  exact ⟨_,delta_map (basis q h X).toMonoidHom hg,rfl⟩

theorem translated (X : Type) [Nonempty X] :
    Translate (incl q h X) (refAt q X) := by
  intro w v c
  rw [incl_of,incl_of,atom,atom,refAt,map_mul,map_mul]
  group

theorem above (X : Type) [Nonempty X] :
    Above (N := color q M) (incl q h X) (refAt q X) (param q start) := by
  intro v
  have ha : param q start v * (refAt q X v.u)⁻¹ ∈ A q T M X := by
    rw [param_zero,refAt]
    refine mem_A.mpr ⟨Subgroup.mul_mem _ (const_axis _ _ _ _)
      (Subgroup.inv_mem _ (const_axis _ _ _ _)),fun u => ?_⟩
    rw [map_mul,map_inv,eval_const,eval_const,map_mul,map_inv,proj_refW,track_bar,mul_inv_cancel]
  obtain ⟨u,hu⟩ := incl_exists q h ha
  exact ⟨u,by rw [hu,inv_mul_cancel_right]⟩

end
end XG.Grid.Multi
