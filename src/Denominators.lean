import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

/-! Saturation has a common denominator over the integers. This works
even when the ambient finitely generated group has torsion. -/
namespace XG.FinDet
variable {M : Type} [AddCommGroup M] (S : Submodule ℤ M)

def sat : Submodule ℤ M where
  carrier := {x | ∃ d : ℕ, 0 < d ∧ d • x ∈ S}
  zero_mem' := ⟨1,by decide,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,mul_pos ha hb,?_⟩
    rw [smul_add,mul_smul,mul_smul,smul_comm a b]
    exact S.add_mem (S.toAddSubgroup.nsmul_mem hx b) (S.toAddSubgroup.nsmul_mem hy a)
  smul_mem' := by
    rintro a x ⟨b,hb,hx⟩
    refine ⟨b,hb,?_⟩
    rw [smul_comm]
    exact S.smul_mem a hx

theorem clear_fg (C : Submodule ℤ M) (hC : C.FG) :
    C ≤ sat S → ∃ d : ℕ, 0 < d ∧ ∀ x ∈ C, d • x ∈ S := by
  induction C,hC using Submodule.fg_induction with
  | singleton x =>
    intro h
    obtain ⟨a,ha,hx⟩ := h (Submodule.subset_span (by rfl : x ∈ ({x}:Set M)))
    refine ⟨a,ha,?_⟩
    intro y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]
    exact S.smul_mem c hx
  | sup C D _ _ ih jh =>
    intro h
    obtain ⟨a,ha,H⟩ := ih (le_trans le_sup_left h)
    obtain ⟨b,hb,J⟩ := jh (le_trans le_sup_right h)
    refine ⟨a*b,mul_pos ha hb,?_⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [smul_add,mul_smul,mul_smul,smul_comm a b]
    exact S.add_mem (S.toAddSubgroup.nsmul_mem (H _ hx) b)
      (S.toAddSubgroup.nsmul_mem (J _ hy) a)

theorem clear [Module.Finite ℤ M] (a : ℕ) (ha : 0 < a) :
    ∃ b : ℕ, 0 < b ∧ ∀ x ∈ S, (∃ z, x = b • z) → ∃ y ∈ S, x = a • y := by
  have hc : (sat S).FG := isNoetherian_def.mp (inferInstance : IsNoetherian ℤ M) _
  obtain ⟨d,hd,H⟩ := clear_fg S _ hc le_rfl
  refine ⟨a*d,mul_pos ha hd,?_⟩
  rintro x hx ⟨z,rfl⟩
  exact ⟨d • z,H z ⟨_,mul_pos ha hd,hx⟩,mul_smul a d z⟩

end XG.FinDet
