import AugFree
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup

/-!
Le calcul de Fox est utilisé pour prouver la liberté des tronqués du
groupe libre. Il donne en même temps les coordonnées à gauche dans la
base des différences des générateurs. Aucune hypothèse de finitude.
-/

namespace XG.Aug
noncomputable section

variable {ι F G M : Type} [Group F] [Group G] [AddCommGroup M]

theorem basis_induction (b : FreeGroupBasis ι F) {C : F → Prop} (x : F)
    (one : C 1) (gen : ∀ i, C (b i)) (inv : ∀ x, C x → C x⁻¹)
    (mul : ∀ x y, C x → C y → C (x*y)) : C x := by
  obtain ⟨w, rfl⟩ := b.repr.symm.surjective x
  induction w using FreeGroup.induction_on with
  | one => rwa [map_one]
  | of i => exact gen i
  | inv_of i h => rw [map_inv]; exact inv _ h
  | mul u v hu hv => rw [map_mul]; exact mul _ _ hu hv

/-- Couple affine pour l'action à gauche de G sur un ℤ[G]-module. -/
@[ext] structure AffinePair (G M : Type) where
  head : G
  tail : M

namespace AffinePair

variable [Module (ZR G) M]

instance : Group (AffinePair G M) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.head * y.head, x.tail + atom x.head • y.tail⟩
  inv x := ⟨x.head⁻¹, -(atom x.head⁻¹ • x.tail)⟩
  mul_assoc x y z := by
    apply AffinePair.ext
    · exact mul_assoc _ _ _
    · change x.tail + atom x.head • y.tail + atom (x.head*y.head) • z.tail =
        x.tail + atom x.head • (y.tail + atom y.head • z.tail)
      rw [atom_mul, mul_smul, smul_add, add_assoc]
  one_mul x := by
    apply AffinePair.ext
    · exact one_mul _
    · change 0 + atom (1 : G) • x.tail = x.tail
      rw [atom_one, one_smul, zero_add]
  mul_one x := by
    apply AffinePair.ext
    · exact mul_one _
    · change x.tail + atom x.head • (0 : M) = x.tail
      rw [smul_zero, add_zero]
  inv_mul_cancel x := by
    apply AffinePair.ext
    · exact inv_mul_cancel _
    · exact neg_add_cancel _

def first : AffinePair G M →* G where
  toFun := head
  map_one' := rfl
  map_mul' _ _ := rfl

variable (b : FreeGroupBasis ι F) (π : F →* G) (v : ι → M)

def walk : F →* AffinePair G M := b.lift (fun i => ⟨π (b i), v i⟩)

@[simp] theorem walk_gen (i : ι) : walk b π v (b i) = ⟨π (b i), v i⟩ := by
  rw [walk, FreeGroupBasis.lift_apply_apply, FreeGroupBasis.repr_apply_coe,
    FreeGroup.lift_apply_of]

@[simp] theorem walk_head (x : F) : (walk b π v x).head = π x := by
  have he : first.comp (walk b π v) = π := by
    apply b.ext_hom
    intro i
    rw [MonoidHom.comp_apply, walk_gen]
    rfl
  exact DFunLike.congr_fun he x

theorem walk_tail (x y : F) :
    (walk b π v (x*y)).tail = (walk b π v x).tail + atom (π x) • (walk b π v y).tail := by
  rw [map_mul]
  change _ + atom (walk b π v x).head • _ = _
  rw [walk_head]

end AffinePair

variable (b : FreeGroupBasis ι F)

def track (x : F) : ι →₀ ZR F :=
  (AffinePair.walk b (MonoidHom.id F) (fun i => Finsupp.single i 1) x).tail

@[simp] theorem track_one : track b 1 = 0 := by
  rw [track, map_one]
  rfl

@[simp] theorem track_gen (i : ι) : track b (b i) = Finsupp.single i 1 := by
  rw [track, AffinePair.walk_gen]

theorem track_mul (x y : F) : track b (x*y) = track b x + atom x • track b y :=
  AffinePair.walk_tail _ _ _ _ _

theorem track_inv (x : F) : track b x⁻¹ = -(atom x⁻¹ • track b x) := by
  rw [eq_neg_iff_add_eq_zero, ← track_mul, inv_mul_cancel, track_one]

def fox : ZR F →ₗ[ℤ] (ι →₀ ZR F) := extend (track b)

@[simp] theorem fox_atom (x : F) : fox b (atom x) = track b x := extend_atom _ _

@[simp] theorem fox_one : fox b 1 = 0 := by rw [← atom_one, fox_atom, track_one]

@[simp] theorem fox_diff (x : F) : fox b (diff x) = track b x := by
  rw [diff_eq, map_sub, fox_atom, fox_one, sub_zero]

theorem fox_mul_diff (z : ZR F) (x : F) :
    fox b (z * diff x) = z • track b x := by
  induction z using atom_induction with
  | zero => rw [zero_mul, map_zero, zero_smul]
  | add y z hy hz => rw [add_mul, map_add, hy, hz, add_smul]
  | smul a z hz => rw [smul_mul_assoc, map_smul, hz, smul_assoc]
  | basis g => rw [atom_diff, map_sub, fox_atom, fox_atom, track_mul, add_sub_cancel_left]

theorem fox_mul_gen (z : ZR F) (i : ι) :
    fox b (z * diff (b i)) = Finsupp.single i z := by
  rw [fox_mul_diff, track_gen, Finsupp.smul_single', mul_one]

def endpoint (v : ι → G) : (ι →₀ ZR G) →ₗ[ℤ] ZR G :=
  Finsupp.lsum ℤ (fun i => LinearMap.mulRight ℤ (diff (v i)))

@[simp] theorem endpoint_single (v : ι → G) (i : ι) (z : ZR G) :
    endpoint v (Finsupp.single i z) = z * diff (v i) := by
  rw [endpoint, Finsupp.lsum_single, LinearMap.mulRight_apply]

theorem endpoint_smul (v : ι → G) (z : ZR G) (w : ι →₀ ZR G) :
    endpoint v (z • w) = z * endpoint v w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, mul_zero]
  | add s t hs ht => rw [smul_add, map_add, map_add, hs, ht, mul_add]
  | single i y => rw [Finsupp.smul_single', endpoint_single, endpoint_single, mul_assoc]

theorem endpoint_track (x : F) : endpoint b (track b x) = diff x := by
  induction x using basis_induction b with
  | one => rw [track_one, map_zero, diff_one]
  | gen i => rw [track_gen, endpoint_single, one_mul]
  | inv x hx =>
    rw [track_inv, map_neg, endpoint_smul, hx]
    have he := XG.mul_diff x⁻¹ x
    rw [inv_mul_cancel, diff_one] at he
    exact (eq_neg_of_add_eq_zero_right he.symm).symm
  | mul x y hx hy =>
    rw [track_mul, map_add, endpoint_smul, hx, hy, add_comm]
    exact (XG.mul_diff x y).symm

theorem fox_endpoint (w : ι →₀ ZR F) : fox b (endpoint b w) = w := by
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add s t hs ht => rw [map_add, map_add, hs, ht]
  | single i y => rw [endpoint_single, fox_mul_gen]

def eps (G : Type) [Group G] : ZR G →ₗ[ℤ] ℤ := extend (fun _ => 1)

@[simp] theorem eps_atom (x : G) : eps G (atom x) = 1 := extend_atom _ _

theorem eps_zero {z : ZR G} (hz : z ∈ fil G 1) : eps G z = 0 := by
  rw [fil_one] at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, rfl⟩ := hz
    rw [diff_eq, map_sub, ← atom_one, eps_atom, eps_atom, sub_self]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, zero_add]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

theorem endpoint_fox (z : ZR F) :
    endpoint b (fox b z) = z - eps F z • (1 : ZR F) := by
  induction z using atom_induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, add_smul, add_sub_add_comm]
  | smul n x hx =>
    rw [map_smul, map_smul, hx, map_smul, smul_sub, smul_assoc]
  | basis x => rw [fox_atom, endpoint_track, eps_atom, one_smul, diff_eq]

theorem endpoint_fox_aug {z : ZR F} (hz : z ∈ fil F 1) : endpoint b (fox b z) = z := by
  rw [endpoint_fox, eps_zero hz, zero_smul, sub_zero]

end
end XG.Aug
