import GridEmbed

/-! A common formula on the largest allowed set of axes. It restricts
literally to smaller axes, and is natural even if a letter disappears. -/
namespace XG.Grid.Multi
noncomputable section
open XG.Col
variable {k m n : ℕ} (q : Table k m n) {T M : Finset (Fin k)} {X Y : Type}
  [Nonempty X] [Nonempty Y] (hM : 3 ≤ M.card) (b : ℕ)

def branch (h : T ⊆ M) (t : Fin k → X → Bool) (Z : Finset (Fin k)) :
    FreeGroup (Index q T M X) →* G q X :=
  (plan q hM b).face (refAt q X) (param q t) (seeds (incl q h X)) Z

theorem branch_of (h : T ⊆ M) (t : Fin k → X → Bool) (Z : Finset (Fin k))
    (w : W q M) (c : Fixed q T M X) :
    branch q hM b h t Z (FreeGroup.of (w,c)) =
      Form.eval (refAt q X) (param q t) ((plan q hM b).corner Z w)
        (atom q (1 : W q M) c.val) := by
  rw [branch,Plan.face_of,seeds,incl_of]

def hub (t : Fin k → X → Bool) (Z : Finset (Fin k)) : A q M M X →* G q X :=
  (branch q hM b (Finset.Subset.refl M) t Z).comp
    (basis q (Finset.Subset.refl M) X).symm.toMonoidHom

theorem hub_atom (t : Fin k → X → Bool) (Z : Finset (Fin k))
    (w : W q M) (c : Letters q M X) (z : A q M M X) (hz : z.val = atom q w c) :
    hub q hM b t Z z =
      Form.eval (refAt q X) (param q t) ((plan q hM b).corner Z w)
        (atom q (1 : W q M) c) := by
  by_cases e : c = cRef q M M X (cBar q M M X c)
  · have ez : z = 1 := Subtype.ext (hz.trans (atom_zero q w e))
    rw [ez,map_one,atom_zero q (1 : W q M) e,Form.eval_one]
  let a : Fixed q M M X := ⟨c,e⟩
  have ez : z = basis q (Finset.Subset.refl M) X (FreeGroup.of (w,a)) :=
    Subtype.ext (hz.trans (basis_of q _ w a).symm)
  rw [ez,hub,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply,branch_of]

def into (h : T ⊆ M) (X : Type) [Nonempty X] :
    FreeGroup (Index q T M X) →* A q M M X :=
  (incl q h X).codRestrict _ (fun g => A_mono h (Finset.Subset.refl _) (incl_mem q h g))

theorem hub_into (h : T ⊆ M) (t : Fin k → X → Bool) (Z : Finset (Fin k)) :
    (hub q hM b t Z).comp (into q h X) = branch q hM b h t Z := by
  apply FreeGroup.ext_hom
  rintro ⟨w,c⟩
  rw [MonoidHom.comp_apply,branch_of,atom_mono q h]
  refine hub_atom q hM b t Z w _ _ ?_
  exact (incl_of q h w c).trans (atom_mono q h w _)

theorem hub_pull (f : X → Y) (t : Fin k → Y → Bool) (Z : Finset (Fin k)) (z : A q M M Y) :
    pull q f (hub q hM b t Z z) = hub q hM b (fun i => t i ∘ f) Z (pullA q M M f z) := by
  let e := Finset.Subset.refl M
  have eq : (pull q f).comp ((hub q hM b t Z).comp (into q e Y)) =
      (hub q hM b (fun i => t i ∘ f) Z).comp ((pullA q M M f).comp (into q e Y)) := by
    rw [hub_into]
    apply FreeGroup.ext_hom
    rintro ⟨w,c⟩
    rw [MonoidHom.comp_apply,branch_of,MonoidHom.comp_apply,MonoidHom.comp_apply]
    rw [Form.eval_map (refAt q (M := M) Y) (param q (M := M) t) (pull q f) (refAt q X) (param q (fun i => t i ∘ f))
        (fun _ => pull_const _ _ _) (param_pull _ _ _),pull_atom q e]
    symm
    refine hub_atom q hM b _ Z w _ _ ?_
    change pull q f (incl q e Y (FreeGroup.of (w,c))) = _
    rw [incl_of,pull_atom q e]
  obtain ⟨g,hg⟩ := (basis q e Y).surjective z
  subst z
  exact DFunLike.congr_fun eq g

end
end XG.Grid.Multi
