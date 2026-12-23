import CayNQuad

/-!
Le renversement du mot sans changement des signes est l'inverse de
l'image par l'endomorphisme qui inverse les générateurs. Ce dernier
agit par −1 en degré un et par 1 en degré deux.
-/
namespace XG.Cayley.Integral
noncomputable section

open scoped Pointwise
variable {H : Type} [Group H] {E F : Type}

theorem diff_product (x y : H) :
    diff (x*y) - (diff x + diff y) ∈ fil H 2 := by
  have he : diff (x*y) - (diff x + diff y) = diff x * diff y := by
    rw [XG.diff_mul,add_sub_add_right_eq_sub,XG.diff_eq y,mul_sub,mul_one]
  rw [he]
  exact fil_mul (Aug.diff_mem_fil x) (Aug.diff_mem_fil y)

theorem diff_cancel (x : H) : diff x + diff x⁻¹ ∈ fil H 2 := by
  have h := diff_product x x⁻¹
  rw [mul_inv_cancel,diff_one,zero_sub] at h
  exact (Submodule.neg_mem_iff _).mp h

theorem delta_pair {s : ℕ} (x y : H) (h : diff x - diff y ∈ fil H s) :
    x*y⁻¹ ∈ delta H s := by
  have he : diff x - diff y = diff (x*y⁻¹) * MonoidAlgebra.of ℤ H y := by
    apply sub_eq_iff_eq_add.mpr
    rw [← XG.diff_mul,inv_mul_cancel_right]
  have z := fil_right h (MonoidAlgebra.of ℤ H y⁻¹)
  rw [he,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one] at z
  exact z

def flip : FreeGroup E →* FreeGroup E :=
  FreeGroup.lift fun x => (FreeGroup.of x)⁻¹

@[simp] theorem flip_of (e : E) : flip (FreeGroup.of e) = (FreeGroup.of e)⁻¹ :=
  FreeGroup.lift_apply_of

theorem flip_map (q : E → F) (x : FreeGroup E) :
    FreeGroup.map q (flip x) = flip (FreeGroup.map q x) := by
  have e : (FreeGroup.map q).comp flip = flip.comp (FreeGroup.map q) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  exact DFunLike.congr_fun e x

theorem flip_linear (f : E → ℤ) (x : FreeGroup E) :
    Nec.linear f (flip x) = -Nec.linear f x := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of i => simp [Nec.linear]
  | inv_of i => simp [Nec.linear]
  | mul x y hx hy =>
    rw [map_mul,Nec.linear_mul,Nec.linear_mul,hx,hy,neg_add]

theorem flip_diff (x : FreeGroup E) :
    diff (flip x) + diff x ∈ fil (FreeGroup E) 2 := by
  induction x using FreeGroup.induction_on with
  | one => simp
  | of a => rw [flip_of,add_comm]; exact diff_cancel _
  | inv_of a => rw [map_inv,flip_of,inv_inv]; exact diff_cancel _
  | mul x y hx hy =>
    have h := Submodule.add_mem _ (Submodule.add_mem _ (diff_product (flip x) (flip y))
      (diff_product x y)) (Submodule.add_mem _ hx hy)
    rw [map_mul]
    convert h using 1
    abel

theorem flip_aug {z : MonoidAlgebra ℤ (FreeGroup E)} (hz : z ∈ fil (FreeGroup E) 1) :
    rmap flip z + z ∈ fil (FreeGroup E) 2 := by
  rw [fil_one] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,rfl⟩ := hz
    rw [rmap_diff]
    exact flip_diff x
  | zero => simp
  | add z t _ _ h g =>
    rw [map_add,add_add_add_comm]
    exact Submodule.add_mem _ h g
  | smul a z _ h =>
    rw [map_smul,← smul_add]
    exact Submodule.smul_mem _ _ h

theorem flip_square {z : MonoidAlgebra ℤ (FreeGroup E)} (hz : z ∈ fil (FreeGroup E) 2) :
    rmap flip z - z ∈ fil (FreeGroup E) 3 := by
  rw [show (2 : ℕ) = 1+1 from rfl,fil_add] at hz
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro x hx y hy
    have h := fil_mul (flip_aug hx) (fil_map flip hy)
    have g := fil_mul hx (flip_aug hy)
    have e := Submodule.sub_mem _ h g
    rw [add_mul,mul_add,add_comm _ (x * rmap flip y),add_sub_add_left_eq_sub] at e
    rw [map_mul]
    exact e
  · intro a b ha hb
    rw [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb

def doubled (x : FreeGroup E) : FreeGroup E := x * (flip x)⁻¹

theorem map_doubled (q : E → F) (x : FreeGroup E) :
    FreeGroup.map q (doubled x) = doubled (FreeGroup.map q x) := by
  rw [doubled,map_mul,map_inv,flip_map]
  rfl

theorem linear_doubled (f : E → ℤ) (x : FreeGroup E) :
    Nec.linear f (doubled x) = 2 * Nec.linear f x := by
  have inv (y : FreeGroup E) : Nec.linear f y⁻¹ = -Nec.linear f y := by simp [Nec.linear]
  rw [doubled,Nec.linear_mul,inv,flip_linear,neg_neg,two_mul]

theorem doubled_deep (x : FreeGroup E) (hx : x ∈ delta (FreeGroup E) 2) :
    doubled x ∈ delta (FreeGroup E) 3 := by
  apply delta_pair
  have h := Submodule.neg_mem _ (flip_square (mem_delta.mp hx))
  rw [rmap_diff,neg_sub] at h
  exact h

#print axioms XG.Cayley.Integral.doubled_deep
end
end XG.Cayley.Integral
