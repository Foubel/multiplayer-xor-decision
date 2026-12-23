import AugFil

/-! Testing a difference bound on any generating family. -/
namespace XG.Jet
noncomputable section
open XG.Aug RightDiff
variable {F M : Type} [Group F] [AddCommGroup M]

def good (d : ℕ) (f : F → M) (P : Submodule ℤ M) : Subgroup F where
  carrier := {g | ∀ z ∈ fil F d, extend f (z * diff g) ∈ P}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    intro z hz
    rw [mul_diff, mul_add, ← mul_assoc, map_add]
    exact P.add_mem (hy _ (fil_right hz _)) (hx z hz)
  inv_mem' {x} hx := by
    intro z hz
    have e := (mul_diff x⁻¹ x).symm
    rw [inv_mul_cancel,diff_one] at e
    rw [eq_neg_of_add_eq_zero_right e, mul_neg, ← mul_assoc, map_neg]
    exact P.neg_mem (hx _ (fil_right hz _))

theorem test (d : ℕ) (f : F → M) (P : Submodule ℤ M)
    (h : ∀ g, g ∈ good d f P) (z : ZR F) (hz : z ∈ fil F (d+1)) :
    extend f z ∈ P := by
  refine fil_succ_induction (C := fun z => extend f z ∈ P) hz ?_ ?_ ?_ ?_
  · simp
  · intro x y hx hy; rw [map_add]; exact P.add_mem hx hy
  · intro a x hx; rw [map_smul]; exact P.smul_mem a hx
  · intro x hx g; exact h g x hx

theorem on_free {Y : Type} (P : Subgroup (FreeGroup Y))
    (h : ∀ y, FreeGroup.of y ∈ P) (g) : g ∈ P := by
  induction g using FreeGroup.induction_on with
  | one => exact P.one_mem
  | of i => exact h i
  | inv_of i ih => exact P.inv_mem ih
  | mul x y hx hy => exact P.mul_mem hx hy

variable {R : Type} [Ring R]

theorem test_van (d : ℕ) (f : F → R) (h : ∀ g, g ∈ good d f ⊥) : Van (d+1) f :=
  (van_iff _ _).mpr (fun z hz => by simpa using (test d f ⊥ h z hz))

theorem good_of_van {d : ℕ} {f : F → R} {g : F} (h : Van d (D g f)) : g ∈ good d f ⊥ := by
  intro z hz
  rw [extend_mul_diff,Submodule.mem_bot]
  exact (van_iff _ _).mp h z hz

theorem van_comp {V : Type} [Group V] (f : F →* V) {u : V → R} {d : ℕ}
    (hu : Van d u) : Van d (u ∘ f) := by
  have he : extend (u ∘ f) = (extend u).comp (rmap f).toLinearMap := by
    apply atom_ext
    intro g
    simp
  rw [van_iff,he]
  intro z hz
  exact (van_iff _ _).mp hu _ (fil_map f hz)

theorem van_deep {g : F} {f : F → R} {d : ℕ} (h : Van d f) (hg : g ∈ delta F d) :
    f g = f 1 := by
  have e := (van_iff _ _).mp h _ (mem_delta.mp hg)
  rw [Aug.diff_eq,← atom_one,map_sub,extend_atom,extend_atom,sub_eq_zero] at e
  exact e

end
end XG.Jet
