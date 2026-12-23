import FiniteLift
import LatDual

/-! Finite-image separation for the whole filtration. At each step,
work inside the intersection with the current finite kernel. This is
what permits the next correction to keep the previous finite test. -/
namespace XG.FinDet
noncomputable section
open XG.Aug
variable {k m n : ℕ} (q : Table k m n) (S : Subgroup (FreeGroup (Fin m)))
  (w : FreeGroup (Fin m))

def fiber {G : Type} [Group G] (f : FreeGroup (Fin n) →* G) :
    Subgroup (FreeGroup (Fin m)) :=
  ⨅ i, f.ker.comap (FreeGroup.map (q i))

theorem mem_fiber {G : Type} [Group G] (f : FreeGroup (Fin n) →* G) {v} :
    v ∈ fiber q f ↔ ∀ i, f (FreeGroup.map (q i) v) = 1 :=
  Subgroup.mem_iInf

def Approx (j : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (f : FreeGroup (Fin n) →* G),
    ∃ y ∈ S, w * y⁻¹ ∈ stage q j ⊓ fiber q f

def restricted (j : ℕ) : AddSubgroup (Heads k n j) where
  carrier := {u | ∃ x ∈ S, x ∈ stage q j ∧ lead q j x = u}
  zero_mem' := ⟨1,S.one_mem,Subgroup.one_mem _,lead_one q j⟩
  add_mem' := by
    rintro u v ⟨x,hx,h,rfl⟩ ⟨y,hy,g,rfl⟩
    exact ⟨x*y,S.mul_mem hx hy,Subgroup.mul_mem _ h g,lead_mul q j h y⟩
  neg_mem' := by
    rintro u ⟨x,hx,h,rfl⟩
    exact ⟨x⁻¹,S.inv_mem hx,Subgroup.inv_mem _ h,lead_neg q j h⟩

theorem advance (j : ℕ) (h : Approx q S w j) : Approx q S w (j+1) := by
  intro G gg fg f
  obtain ⟨y,hy,hyw⟩ := h G f
  let L := restricted q (S ⊓ fiber q f) j
  let π := QuotientAddGroup.mk' L
  have mem : lead q j (w*y⁻¹) ∈ L := by
    have : Module.Finite ℤ (Trunc (FreeGroup (Fin n)) (j+1)) := finite_trunc _
    have : Module.Finite ℤ (Heads k n j) := by unfold Heads; infer_instance
    have : AddGroup.FG (Heads k n j) := Module.Finite.iff_addGroup_fg.mp ‹_›
    by_contra hn
    obtain ⟨b,hb,P,hP⟩ := Lat.fg_character (π (lead q j (w*y⁻¹)))
      (mt (QuotientAddGroup.eq_zero_iff _).mp hn)
    obtain ⟨K,gK,fK,p,hp⟩ := finite_test (Fin n) (j+1) b (by omega)
    obtain ⟨z,hz,hzw⟩ := h (G × K) (f.prod p)
    have hz' := (mem_fiber q (f.prod p)).mp hzw.2
    have hzf : w*z⁻¹ ∈ fiber q f :=
      (mem_fiber q f).mpr fun i => congrArg Prod.fst (hz' i)
    choose u hu using fun i => hp _ (show p (FreeGroup.map (q i) (w*z⁻¹)) = 1 from
      congrArg Prod.snd (hz' i))
    have van : P (π (lead q j (w*z⁻¹))) = 0 := by
      have hh : lead q j (w*z⁻¹) = b • u := funext hu
      rw [hh,map_nsmul,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    have hsub : (w*y⁻¹)⁻¹ * (w*z⁻¹) ∈ S := by
      simpa [mul_assoc] using S.mul_mem hy (S.inv_mem hz)
    have hl : π (lead q j ((w*y⁻¹)⁻¹ * (w*z⁻¹))) = 0 := by
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      exact ⟨_, ⟨hsub, Subgroup.mul_mem _ (Subgroup.inv_mem _ hyw.2) hzf⟩,
        Subgroup.mul_mem _ (Subgroup.inv_mem _ hyw.1) hzw.1,rfl⟩
    have h' := congrArg P hl
    rw [lead_mul q j ((stage q j).inv_mem hyw.1),lead_neg q j hyw.1,map_add,map_add,
      map_neg,map_neg,van,add_zero,map_zero,neg_eq_zero] at h'
    exact hP h'
  obtain ⟨z,hz,hz',eq⟩ := (show ∃ z ∈ S ⊓ fiber q f,
      z ∈ stage q j ∧ lead q j z = lead q j (w*y⁻¹) from mem)
  refine ⟨z*y,S.mul_mem hz.1 hy,?_⟩
  rw [mul_inv_rev,← mul_assoc]
  refine ⟨?_,Subgroup.mul_mem _ hyw.2 (Subgroup.inv_mem _ hz.2)⟩
  change w*y⁻¹*z⁻¹ ∈ stage q (j+1)
  rw [← lead_ker,lead_mul q j hyw.1,lead_neg q j hz',eq,add_neg_cancel]

theorem approximate (h : ∀ (G : Type) [Group G] [Finite G] (f : FreeGroup (Fin n) →* G),
    ∃ y ∈ S, ∀ i, f (FreeGroup.map (q i) y) = f (FreeGroup.map (q i) w))
    (j : ℕ) : ∃ y ∈ S, w*y⁻¹ ∈ stage q j := by
  have H (d : ℕ) : Approx q S w d := by
    induction d with
    | zero =>
      intro G g F f
      obtain ⟨y,hy,ey⟩ := h G f
      refine ⟨y,hy,(mem_stage q _).mpr (by simp),(mem_fiber q f).mpr ?_⟩
      intro i
      rw [map_mul,map_inv,map_mul,map_inv,ey,mul_inv_cancel]
    | succ d ih => exact advance q S w d ih
  obtain ⟨y,hy,he⟩ := H j Unit 1
  exact ⟨y,hy,he.1⟩

#print axioms approximate
end
end XG.FinDet
