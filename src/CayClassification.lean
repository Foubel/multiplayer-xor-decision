import CayTransfer
import CayNIntegral
import CayWord
import MagnusWitt

/-! The four-way criterion with unrestricted repetitions. A single
explicit depth is sufficient for the passage to an exact refutation. -/
namespace XG.Cayley
noncomputable section
open scoped Classical
variable {G : Type} [Group G]

def CyclicTwo (G : Type) [Group G] := ∃ Q : Sylow 2 G, IsCyclic Q

theorem exact_at (hr : TrueRefutation G) (n : ℕ) : OddAt G n := by
  obtain ⟨w,hw,hu⟩ := true_iff.mp hr
  exact ⟨w,fun a => (hw a).symm ▸ (delta (FreeGroup G) n).one_mem,hu⟩

theorem all_if_cyclic [Finite G] (h : CyclicTwo G) (n : ℕ) : OddAt G n := by
  obtain ⟨P,hP⟩ := h
  exact suffices_transfer P hP n

theorem cyclic_of_three [Fintype G] (h : OddAt G 3) : CyclicTwo G := by
  obtain ⟨w,hw,hu⟩ := h
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  exact ⟨P,necessary w hw hu _⟩

theorem recover [Fintype G] (h : OddAt G (Grid.bound (Fintype.card G) 2)) :
    TrueRefutation G := by
  obtain ⟨w,hw,hu⟩ := h
  let e := Fintype.equivFin G
  let q : Pointed.Table (Fintype.card G) (Bool × G) (fun _ => G) :=
    fun i z => some (questions (e.symm i) z)
  have he (i) : Pointed.read q i = FreeGroup.map (questions (e.symm i)) := by
    apply FreeGroup.ext_hom
    intro z
    rw [Pointed.read_of,FreeGroup.map.of]
    rfl
  have hn : 0 < Grid.bound (Fintype.card G) 2 :=
    lt_of_lt_of_le (by decide) (Pointed.lifting.1 _ 2 le_rfl)
  obtain ⟨v,hv,heq⟩ := Pointed.lift_word q 2 le_rfl w (fun i => by
    rw [he]; exact (delta_deep hn).mp (hw _))
  apply true_iff.mpr
  refine ⟨w*v⁻¹, fun a => ?_, ?_⟩
  · have eq := heq (e a)
    rw [he,Equiv.symm_apply_apply] at eq
    rw [map_mul,map_inv,eq,mul_inv_cancel]
  · rw [map_mul,map_inv,delta2_zero sign ((delta_deep (by decide : 0 < 2)).mpr hv),
      inv_one,mul_one]
    exact hu

theorem classification (G : Type) [Group G] [Fintype G] :
    (TrueRefutation G ↔ CyclicTwo G) ∧ (TrueRefutation G ↔ OddAt G 3) ∧
    (TrueRefutation G ↔ ∀ n : ℕ, OddAt G n) ∧
    (TrueRefutation G ↔ ∀ P : Sylow 2 G, IsCyclic P) := by
  have h : TrueRefutation G ↔ CyclicTwo G := ⟨fun r => cyclic_of_three (exact_at r 3),
    fun c => recover (all_if_cyclic c _)⟩
  refine ⟨h,⟨fun r => exact_at r 3, fun r => h.mpr (cyclic_of_three r)⟩,
    ⟨exact_at,fun all => recover (all _)⟩,?_⟩
  constructor
  · intro r
    obtain ⟨w,hw,hu⟩ := exact_at r 3
    exact necessary w hw hu
  · intro c
    obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
    exact h.mpr ⟨P,c P⟩

/-- Class s means triviality modulo γ_(s+1). -/
def RefutesAtClass (G : Type) [Group G] (s : ℕ) : Prop :=
  ∃ w : FreeGroup (Bool × G),
    (∀ a, FreeGroup.map (questions a) w ∈ MW.gamma (FreeGroup G) (s+1)) ∧ sign w ≠ 1

theorem refutes_iff (G : Type) [Group G] (s : ℕ) :
    RefutesAtClass G s ↔ OddAt G (s+1) := by
  simp only [OddAt,RefutesAtClass,MW.magnus_witt]

theorem class_two (G : Type) [Group G] [Fintype G] :
    (TrueRefutation G ↔ RefutesAtClass G 2) ∧
    (TrueRefutation G ↔ ∀ s ≥ 1, RefutesAtClass G s) := by
  rw [refutes_iff]
  refine ⟨(classification G).2.1, ⟨fun r s _ => (refutes_iff G s).mpr (exact_at r _),?_⟩⟩
  exact fun h => (classification G).2.1.mpr ((refutes_iff G 2).mp (h 2 (by decide)))

theorem integral (G : Type) [Group G] [Fintype G] :
    (CyclicTwo G → O₂ G = Set.range (marginVector G)) ∧
    (¬CyclicTwo G → O₂ G = Set.range (fun r : ℤ => marginVector G (2*r))) := by
  refine ⟨fun hc => O₂_cyclic (all_if_cyclic hc 3),fun h => ?_⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  exact O₂_noncyclic ⟨P,fun c => h ⟨P,c⟩⟩

#print axioms classification
#print axioms class_two
#print axioms integral
end
end XG.Cayley
