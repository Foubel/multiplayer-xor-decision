import DifferenceTest
import Primitive
import Split

/-! Integral jets on free groups. Rather than identifying the homogeneous
pieces of a group ring, we integrate the first-order data recursively.
Each step gains exactly one compared with the intrinsic augmentation order. -/
namespace XG.Jet
noncomputable section
open XG.Aug RightDiff SemidirectProduct
variable {Y Z : Type} [Group Z]

def series (L : Y → ZR Z) : ℕ → FreeGroup Y → ZR Z
  | 0 => fun _ => 1
  | j+1 => fun x => 1 + Prim.integrate (fun y a => series L j a * L y) x

@[simp] theorem series_one (L : Y → ZR Z) (j : ℕ) : series L j 1 = 1 := by
  cases j <;> simp [series]

theorem series_step (L : Y → ZR Z) (j : ℕ) (g : FreeGroup Y) (y : Y) :
    series L (j+1) (g * FreeGroup.of y) = series L (j+1) g + series L j g * L y := by
  simp only [series, Prim.integrate_letter, add_assoc]

variable (B : FreeGroup Y →* Z) (L : Y → ZR Z)
def err (j : ℕ) (g : FreeGroup Y) := atom (B g) - series L j g

theorem err_deriv (j : ℕ) (y : Y) (z : ZR (FreeGroup Y)) :
    extend (err B L (j+1)) (z * diff (FreeGroup.of y)) =
    rmap B z * (diff (B (FreeGroup.of y)) - L y) + extend (err B L j) z * L y := by
  induction z using atom_induction with
  | zero => simp
  | add s t hs ht =>
    rw [add_mul,map_add,hs,ht,map_add,map_add,add_mul,add_mul]
    abel
  | smul n s hs =>
    rw [smul_mul_assoc,map_smul,hs,smul_add,map_smul,map_smul,smul_mul_assoc,smul_mul_assoc]
  | basis g =>
    rw [atom_diff,map_sub,extend_atom,extend_atom,rmap_atom,extend_atom]
    simp only [err,series_step,map_mul,atom_mul,Aug.diff_eq]
    noncomm_ring

theorem error_gain (h : ∀ y, diff (B (FreeGroup.of y)) - L y ∈ fil Z 2)
    (j : ℕ) (z : ZR (FreeGroup Y)) (hz : z ∈ fil (FreeGroup Y) j) :
    extend (err B L j) z ∈ fil Z (j+1) := by
  induction j generalizing z with
  | zero =>
    induction z using atom_induction with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy =>
      rw [map_add]; exact Submodule.add_mem _ (hx Submodule.mem_top) (hy Submodule.mem_top)
    | smul n x hx =>
      rw [map_smul]; exact Submodule.smul_mem _ n (hx Submodule.mem_top)
    | basis g =>
      rw [extend_atom]; exact diff_mem_fil (B g)
  | succ j ih =>
    refine test j (err B L (j+1)) (fil Z (j+2)) (on_free _ ?_) z hz
    intro y x hx
    rw [err_deriv]
    have hy : L y ∈ fil Z 1 := by
      have e := Submodule.sub_mem (fil Z 1) (diff_mem_fil (B (FreeGroup.of y)))
        (fil_anti (by decide : 1 ≤ 2) (h y))
      rwa [sub_sub_cancel] at e
    exact Submodule.add_mem _ (fil_mul (fil_map B hx) (h y)) (fil_mul (m := j+1) (n := 1) (ih x hx) hy)

theorem approx (h : ∀ y, diff (B (FreeGroup.of y)) - L y ∈ fil Z 2)
    {j : ℕ} {g : FreeGroup Y} (hg : g ∈ delta (FreeGroup Y) j) :
    atom (B g) - series L j g ∈ fil Z (j+1) := by
  have e := error_gain B L h j _ (mem_delta.mp hg)
  rw [Aug.diff_eq,← atom_one,map_sub,extend_atom,extend_atom] at e
  simpa only [err,map_one,atom_one,series_one,sub_self,sub_zero] using e

theorem same_linear {j : ℕ} {g : FreeGroup Y} (hg : g ∈ delta (FreeGroup Y) j)
    (B C : FreeGroup Y →* Z)
    (h : ∀ y, diff (B (FreeGroup.of y)) - diff (C (FreeGroup.of y)) ∈ fil Z 2) :
    B g * (C g)⁻¹ ∈ delta Z (j+1) := by
  let L' := fun y => diff (C (FreeGroup.of y))
  have b := approx B L' h hg
  have c := approx C L' (by intro y; simp [L']) hg
  have e := Submodule.sub_mem _ b c
  rw [sub_sub_sub_cancel_right] at e
  rw [mem_delta,Aug.diff_eq,atom_mul]
  have r := fil_right e (atom (C g)⁻¹)
  rwa [sub_mul,← atom_mul (C g),mul_inv_cancel,atom_one] at r

end
end XG.Jet
