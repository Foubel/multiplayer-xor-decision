import AugK
import AugFox
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A simultaneous Fox decomposition. For a generating family v of a
subgroup of a free group, we need linear coordinates, not uniqueness in v.
Take a free basis of the subgroup, then resolve each of its differences
in the desired generators. This bypasses the choice of a coloured forest. -/
namespace XG.Col
noncomputable section
open XG.Aug
variable {W V : Type} [Group W] (v : V → W)

def resolved : Subgroup W where
  carrier := {u | ∃ d, endpoint v d = diff u}
  one_mem' := ⟨0, by simp⟩
  mul_mem' {x y} := by
    rintro ⟨a, ha⟩ ⟨b,hb⟩
    refine ⟨a + atom x • b, ?_⟩
    rw [map_add,endpoint_smul,ha,hb,add_comm]
    exact (XG.mul_diff x y).symm
  inv_mem' {x} := by
    rintro ⟨a,ha⟩
    refine ⟨-(atom x⁻¹ • a), ?_⟩
    rw [map_neg,endpoint_smul,ha]
    have he := XG.mul_diff x⁻¹ x
    rw [inv_mul_cancel, diff_one] at he
    exact (eq_neg_of_add_eq_zero_right he.symm).symm

theorem resolved_v (i : V) : v i ∈ resolved v :=
  ⟨Finsupp.single i 1, by rw [endpoint_single,one_mul]⟩

abbrev Coord (V W : Type) := V →₀ ZR W

section
variable [IsFreeGroup W]
abbrev bas : FreeGroupBasis (IsFreeGroup.Generators (resolved v)) (resolved v) :=
  IsFreeGroup.basis _

def data (i : IsFreeGroup.Generators (resolved v)) : Coord V W :=
  (show ∃ d, endpoint v d = diff (bas v i : W) from (bas v i).property).choose

def coc (u : resolved v) : Coord V W :=
  (AffinePair.walk (bas v) (resolved v).subtype (data v) u).tail

theorem coc_mul (x y : resolved v) :
    coc v (x*y) = coc v x + atom (x:W) • coc v y :=
  AffinePair.walk_tail _ _ _ _ _

@[simp] theorem coc_one : coc v 1 = 0 := by rw [coc,map_one]; rfl

theorem coc_resolves (x : resolved v) : endpoint v (coc v x) = diff (x:W) := by
  induction x using basis_induction (bas v) with
  | one => simp
  | gen i =>
    rw [coc,AffinePair.walk_gen]
    exact (show ∃ d, endpoint v d = diff (bas v i : W) from (bas v i).property).choose_spec
  | inv x hx =>
    have e : coc v x⁻¹ = -(atom ((x:W)⁻¹) • coc v x) := by
      rw [eq_neg_iff_add_eq_zero]
      exact (coc_mul v x⁻¹ x).symm.trans (by rw [inv_mul_cancel,coc_one])
    rw [e,map_neg,endpoint_smul,hx]
    have he := XG.mul_diff (x:W)⁻¹ x
    rw [inv_mul_cancel, diff_one] at he
    exact (eq_neg_of_add_eq_zero_right he.symm).symm
  | mul x y hx hy =>
    rw [coc_mul,map_add,endpoint_smul,hx,hy,add_comm]
    exact (XG.mul_diff _ _).symm

def rep (w : W) := Quotient.out (w : W ⧸ resolved v)
def rem (w : W) : resolved v :=
  ⟨(rep v w)⁻¹ * w, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩

omit [IsFreeGroup W] in
theorem rep_mul (w : W) (u : resolved v) : rep v (w*u) = rep v w := by
  have e : (w : W ⧸ resolved v) = ((w*(u:W) : W) : W ⧸ resolved v) :=
    QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact u.property)
  exact congrArg Quotient.out e.symm

def deriv (w : W) := atom (rep v w) • coc v (rem v w)

theorem deriv_mul (w : W) (u : resolved v) :
    deriv v (w*u) = deriv v w + atom w • coc v u := by
  have er : rem v (w*u) = rem v w * u := by
    apply Subtype.ext
    change (rep v (w*u))⁻¹ * (w*(u:W)) = (rep v w)⁻¹ * w * (u:W)
    rw [rep_mul,mul_assoc]
  have e : rep v w * rem v w = w := mul_inv_cancel_left _ _
  rw [deriv,er,rep_mul,coc_mul,smul_add,← mul_smul,← atom_mul,e]
  rfl

def peel : ZR W →ₗ[ℤ] Coord V W := extend (deriv v)

theorem peel_mul (z : ZR W) (u : resolved v) :
    peel v (z * diff (u:W)) = z • coc v u := by
  induction z using atom_induction with
  | zero => rw [zero_mul, map_zero,zero_smul]
  | add y z hy hz => rw [add_mul,map_add,hy,hz,add_smul]
  | smul a z hz => rw [smul_mul_assoc,map_smul,hz,smul_assoc]
  | basis g =>
    rw [peel,atom_diff,map_sub,extend_atom,extend_atom,deriv_mul,add_sub_cancel_left]

end
end
end XG.Col
