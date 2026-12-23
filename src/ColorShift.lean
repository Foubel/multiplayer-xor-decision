import ColorFirst

/-! First-order formula at every vertex of a plan. -/
namespace XG.Col
noncomputable section
open XG.Aug
variable {W I G C : Type} [Group W] [Group G] {N : I → Subgroup W}
  (ι : FreeGroup (W × C) →* G) (r : W → G)

def Translate : Prop := ∀ w v c,
  ι (FreeGroup.of (w*v,c)) = r w * ι (FreeGroup.of (v,c)) * (r w)⁻¹

def seeds (c : C) := ι (FreeGroup.of (1,c))

def linear (W : Type) [Group W] (c : C) : ZR W →ₗ[ℤ] ZR (FreeGroup (W × C)) :=
  extend fun w => diff (FreeGroup.of (w,c))

@[simp] theorem linear_atom (w : W) (c : C) :
    linear W c (atom w) = diff (FreeGroup.of (w,c)) := extend_atom _ _

theorem linear_shift (c : C) (w : W) (z : ZR W) :
    linear W c (atom w * z) =
      rmap (Split.shift W C w).toMonoidHom (linear W c z) := by
  induction z using atom_induction with
  | zero => simp
  | add s t hs ht => rw [mul_add,map_add,hs,ht,map_add,map_add]
  | smul a s hs => rw [mul_smul_comm,map_smul,hs,map_smul,map_smul]
  | basis v => rw [← atom_mul, linear_atom,linear_atom,rmap_diff]; simp

theorem translate_all (h : Translate ι r) (w : W) (z : FreeGroup (W × C)) :
    ι (Split.shift W C w z) = r w * ι z * (r w)⁻¹ := by
  have e : ι.comp (Split.shift W C w).toMonoidHom =
      (MulAut.conj (r w)).toMonoidHom.comp ι := by
    apply FreeGroup.ext_hom
    rintro ⟨v,c⟩
    rw [MonoidHom.comp_apply]
    change ι (Split.shift W C w (FreeGroup.of (v,c))) = _
    rw [Split.shift_of]
    exact h w v c
  exact DFunLike.congr_fun e z

theorem translate_acts (h : Translate ι r) (c : C) : Acts ι (linear W c) r := by
  rintro w x a ⟨y,rfl,hy⟩
  refine ⟨_, translate_all ι r h w y, ?_⟩
  rw [linear_shift]
  have e := fil_map (Split.shift W C w).toMonoidHom hy
  rw [map_sub,rmap_diff] at e
  exact e

theorem move (hr : Translate ι r) {p : Mark N → G} (hp : Above ι r p)
    (s : Form N) (c : C) :
    First ι (linear W c) (Form.eval r p s (seeds ι c)) s.lin := by
  have e : First ι (linear W c) (seeds ι c) 1 :=
    ⟨FreeGroup.of (1,c),rfl,by rw [← atom_one,linear_atom,sub_self]; exact Submodule.zero_mem _⟩
  simpa only [mul_one] using First.apply (translate_acts ι r hr c) hp s e

variable [DecidableEq I] {J : Finset I} {b d : ℕ} (R : Plan N J (fun _ => b) d)

def slope (Z : Finset I) (y : W × C) : ZR (FreeGroup (W × C)) :=
  linear W y.2 (R.corner Z y.1).lin

theorem lift_face (hr : Translate ι r) {p : Mark N → G} (hp : Above ι r p)
    (Z : Finset I) :
    ∃ B : FreeGroup (W × C) →* FreeGroup (W × C),
      ι.comp B = R.face r p (seeds ι) Z ∧
      ∀ y, diff (B (FreeGroup.of y)) - slope R Z y ∈ fil (FreeGroup (W × C)) 2 := by
  have hh : ∀ y : W × C, ∃ t, ι t = R.face r p (seeds ι) Z (FreeGroup.of y) ∧
      diff t - slope R Z y ∈ fil (FreeGroup (W × C)) 2 := by
    rintro ⟨w,c⟩
    rw [Plan.face_of]
    exact move ι r hr hp _ c
  choose v h1 h2 using hh
  refine ⟨FreeGroup.lift v,?_,?_⟩
  · apply FreeGroup.ext_hom
    intro y
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,h1]
  · intro y; rw [FreeGroup.lift_apply_of]; exact h2 _

end
end XG.Col
