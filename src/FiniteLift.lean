import TruncFinite
import Denominators
import Lattices
import Witness

/-! Congruence separation along the augmentation filtration. Work backwards
from the truncation level. At each step fix a finite detector for the next
level and take a multiple of its exponent as well as that of the sign group.
This avoids any effective Smith form, and needs no torsion-free assumption. -/
namespace XG.FinDet
noncomputable section
open XG.Aug
variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (j : ℕ)

def stage : Subgroup (FreeGroup (Fin m)) :=
  ⨅ i, (delta (FreeGroup (Fin n)) j).comap (FreeGroup.map (q i))

theorem mem_stage {w} : w ∈ stage q j ↔
    ∀ i, diff (FreeGroup.map (q i) w) ∈ fil (FreeGroup (Fin n)) j :=
  Subgroup.mem_iInf

abbrev Heads (k n j : ℕ) := Fin k → Trunc (FreeGroup (Fin n)) (j+1)

def lead (w : FreeGroup (Fin m)) : Heads k n j :=
  fun i => (fil (FreeGroup (Fin n)) (j+1)).mkQ (diff (FreeGroup.map (q i) w))

theorem lead_ker (w) : lead q j w = 0 ↔ w ∈ stage q (j+1) := by
  rw [mem_stage,funext_iff]
  simp [lead,Submodule.Quotient.mk_eq_zero]

theorem lead_mul {x} (hx : x ∈ stage q j) (y) :
    lead q j (x*y) = lead q j x + lead q j y := by
  funext i
  simp only [lead, Pi.add_apply, map_mul,← map_add]
  apply (Submodule.Quotient.eq _).mpr
  rw [diff_mul, add_sub_add_right_eq_sub]
  have h := fil_mul ((mem_stage q j).mp hx i)
    (diff_mem_fil (FreeGroup.map (q i) y))
  rwa [XG.diff_eq (FreeGroup.map (q i) y),mul_sub,mul_one] at h

@[simp] theorem lead_one : lead q j 1 = 0 :=
  (lead_ker q j _).mpr (Subgroup.one_mem _)

theorem lead_neg {x} (hx : x ∈ stage q j) :
    lead q j x⁻¹ = -(lead q j x) := by
  apply eq_neg_of_add_eq_zero_right
  rw [← lead_mul q j hx,mul_inv_cancel,lead_one]

theorem lead_pow {x} (hx : x ∈ stage q j) (a : ℕ) :
    lead q j (x ^ a) = a • lead q j x := by
  induction a with
  | zero => rw [pow_zero,lead_one,zero_smul]
  | succ a ih =>
    rw [pow_succ,lead_mul q j ((stage q j).pow_mem hx a),ih,add_smul,one_smul]

def leadRange : AddSubgroup (Heads k n j) where
  carrier := {u | ∃ w ∈ stage q j, lead q j w = u}
  zero_mem' := ⟨1,Subgroup.one_mem _,lead_one q j⟩
  add_mem' := by
    rintro u v ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x*y,Subgroup.mul_mem _ hx hy,lead_mul q j hx y⟩
  neg_mem' := by
    rintro u ⟨x,hx,rfl⟩
    exact ⟨x⁻¹, Subgroup.inv_mem _ hx,lead_neg q j hx⟩

/-- At each layer one can force the existence of an exact a-th power
correction of its head by requiring triviality of a finite image. -/
theorem finite_head (a : ℕ) (ha : 0 < a) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (p : FreeGroup (Fin n) →* H),
      ∀ w ∈ stage q j, (∀ i, p (FreeGroup.map (q i) w) = 1) →
        ∃ y ∈ stage q j, lead q j w = lead q j (y^a) := by
  have : Module.Finite ℤ (Trunc (FreeGroup (Fin n)) (j+1)) := finite_trunc _
  have : Module.Finite ℤ (Heads k n j) := by unfold Heads; infer_instance
  obtain ⟨b,hb,Hb⟩ := clear (leadRange q j).toIntSubmodule a ha
  obtain ⟨H,g,fin,p,hp⟩ := finite_test (Fin n) (j+1) b hb
  refine ⟨H,g,fin,p,?_⟩
  intro w hw he
  choose z hz using fun i => hp _ (he i)
  obtain ⟨u,hu,eq⟩ := Hb (lead q j w)
    (show lead q j w ∈ leadRange q j from ⟨w,hw,rfl⟩) ⟨z,funext hz⟩
  obtain ⟨y,hy,rfl⟩ := (show u ∈ leadRange q j from hu)
  exact ⟨y,hy,eq.trans (lead_pow q j hy a).symm⟩

def DetectAt : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : FreeGroup (Fin n) →* G),
    ∀ w ∈ stage q j, (∀ i, f (FreeGroup.map (q i) w) = 1) → score t w = 1

theorem descend (h : DetectAt q t (j+1)) : DetectAt q t j := by
  obtain ⟨G,g,fin,f,hf⟩ := h
  let a := Nat.card (G × Multiplicative (ZMod 2))
  have ha : 0 < a := Nat.card_pos
  have ea (u : G) : u ^ a = 1 :=
    congrArg Prod.fst (pow_card_eq_one' (x := (u,(1 : Multiplicative (ZMod 2)))))
  have et (u : Multiplicative (ZMod 2)) : u ^ a = 1 :=
    congrArg Prod.snd (pow_card_eq_one' (x := ((1 : G),u)))
  obtain ⟨H,gh,fh,p,hp⟩ := finite_head q j a ha
  refine ⟨G × H,inferInstance,inferInstance,f.prod p,?_⟩
  intro w hw he
  obtain ⟨y,hy,hwy⟩ := hp w hw (fun i => congrArg Prod.snd (he i))
  have hy' := (stage q j).pow_mem hy a
  have hc : w * (y ^ a)⁻¹ ∈ stage q (j+1) := by
    rw [← lead_ker,lead_mul q j hw,lead_neg q j hy',hwy,add_neg_cancel]
  have hx (i) : f (FreeGroup.map (q i) (w * (y ^ a)⁻¹)) = 1 := by
    have e : f (FreeGroup.map (q i) w) = 1 := congrArg Prod.fst (he i)
    simp only [map_mul,map_inv,map_pow,ea,e,inv_one,mul_one]
  simpa only [map_mul,map_inv,map_pow,et,inv_one,mul_one] using hf _ hc hx

theorem to_detected (h : DetectAt q t j) : Detected q t := by
  induction j with
  | zero =>
    obtain ⟨G,g,fin,f,hf⟩ := h
    exact ⟨G,g,fin,f,fun w => hf w ((mem_stage q 0).mpr (by simp))⟩
  | succ j ih => exact ih (descend q t j h)

/-- No effectiveness of the truncation level is required. -/
theorem of_truncated (hj : 0 < j) (h : Truncated q t j) : Detected q t := by
  apply to_detected q t j
  refine ⟨Unit,inferInstance,inferInstance,1,fun w hw _ => h w ?_⟩
  intro i
  exact (delta_deep hj).mp ((mem_stage q j).mp hw i)

theorem detected_iff (q : Table k m n) (t : Targets m) (s : ℕ) (hs : 0 < s)
    (hl : LiftAt q s 2) : Detected q t ↔ Valid q t := by
  constructor
  · rintro ⟨G,g,fin,f,hf⟩ w hw
    exact hf _ (fun i => by rw [hw i, map_one])
  · exact fun h => of_truncated q t s hs ((hl.valid q t).mp h)
end
end XG.FinDet
