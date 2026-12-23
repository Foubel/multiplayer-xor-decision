import CycBound
import CycPvmPerfect
import CycKernelFast

/-! Equivalence for cyclic answers. One common dimension bound depends
on k, m and r alone. The law is used only for the value statements. -/
namespace XG.Cyclic
variable {k m n r : ℕ} [NeZero r]
variable (q : Table k m n) (t : Targets m r)
universe u

def fast : Bool :=
  let s := RatPoly.degree k
  Bits.CycKernel.fast r (RatPoly.budget k m s) (fun j i => (RatPoly.gram q s j i).natAbs)
    (labels k s t)

theorem fast_eq : fast q t = decision q t :=
  Bits.CycKernel.fast_eq _ _ _ _

theorem fast_spec : fast q t = true ↔ Valid q t := by rw [fast_eq,decision_spec]

theorem tensor_valid : TensorPerfect q t ↔ Valid q t := by
  constructor
  · intro h
    by_cases hm : m = 0
    · subst m
      intro w _
      have : score t = 1 := FreeGroup.ext_hom _ _ (fun j => Fin.elim0 j)
      rw [this]
      rfl
    have hm' : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hl : Law (fun _ : Fin m => (m : ℝ)⁻¹) :=
      ⟨fun _ => inv_pos.mpr hm', by simp [hm'.ne']⟩
    exact value_to_valid.{0} q t _ hl (tensor_to_value q t _ hl h)
  · intro h
    obtain ⟨d,_,hw⟩ := (bounded_witness q t).mp h
    exact ⟨d,witness_tensor q t hw⟩

theorem bounded_tensor :
    TensorPerfect q t ↔ ∃ d ≤ dim k m r, PVMAtDim q t d := by
  constructor
  · intro h
    obtain ⟨d,hb,h'⟩ := decision_tensor q t
      ((decision_spec _ _).mpr ((tensor_valid q t).mp h))
    exact ⟨d,hb,(atDim_iff q t d).mp h'⟩
  · rintro ⟨d,_,hd⟩
    exact ⟨d,(atDim_iff q t d).mpr hd⟩

theorem projective (p : Fin m → ℝ) (hp : Law p) :
    (commutingValue.{u} q t p = 1 ↔ 1 ∈ outcomes.{u} q t p) ∧
    (1 ∈ outcomes.{u} q t p ↔ TensorPerfect q t) ∧
    (TensorPerfect q t ↔ ∃ d ≤ dim k m r, PVMAtDim q t d) ∧
    (TensorPerfect q t ↔ decision q t = true) ∧
    (decision q t = true ↔ LatticeTest q t (Grid.bound k 2)) := by
  have c := (tensor_valid q t).mpr ∘ value_to_valid.{u} q t p hp
  have a := attained_to_value.{u} q t p hp
  have b := tensor_to_outcomes.{u} q t p hp
  exact ⟨⟨b ∘ c,a⟩,⟨c ∘ a,b⟩,bounded_tensor q t,
    (tensor_valid q t).trans (decision_spec q t).symm,decision_lattice q t⟩

#print axioms fast_spec
#print axioms tensor_valid
#print axioms projective
end XG.Cyclic
