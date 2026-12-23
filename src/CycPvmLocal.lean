import CycPvmEquiv
import PvmCoord

/-! Spectral conversion on finite tensor products preserves the action on
a single tensor coordinate. No extra clock or ancillary factor is needed. -/
namespace XG.Cyclic
noncomputable section

variable {k m n r D : ℕ} [NeZero r]

namespace Factor
open Binary.Factor

/-- A matrix on the i-th tensor coordinate acts by a ring homomorphism. -/
def inflate (d : Fin k → ℕ) (i : Fin k) : Mat (d i) →+* (Hilbert d →L[ℂ] Hilbert d) where
  toFun := act i
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    ext a
    simp [act_apply]
  map_one' := ContinuousLinearMap.ext (act_one i)
  map_add' A B := ContinuousLinearMap.ext (act_add i A B)
  map_mul' A B := ContinuousLinearMap.ext (act_mul i A B)

theorem inflate_smul (d : Fin k → ℕ) (i : Fin k) (c : ℂ) (A : Mat (d i)) :
    inflate d i (c • A) = c • inflate d i A := by
  apply ContinuousLinearMap.ext
  intro v
  ext a
  change act i (c • A) v a = c * act i A v a
  simp only [act_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem inflate_iff (i : Fin k) (T : Space k D →L[ℂ] Space k D) :
    (∃ A : Fin D → Fin D → ℂ, ∀ v : Space k D, ∀ a : BasisIdx k D,
      T v a = ∑ b, A (a i) b * v (Function.update a i b)) ↔
    ∃ A : Mat D, inflate (fun _ => D) i A = T := by
  constructor
  · rintro ⟨A,h⟩
    refine ⟨Matrix.of A,ContinuousLinearMap.ext (fun v => ?_)⟩
    ext a
    exact (h v a).symm
  · rintro ⟨A,rfl⟩
    exact ⟨A,fun _ _ => rfl⟩

end Factor

namespace PVM
open Factor

def Local (M : PVM k n r (Space k D)) : Prop :=
  ∀ i x a, ∃ A : Fin D → Fin D → ℂ, ∀ v : Space k D, ∀ b : BasisIdx k D,
    M.P i x a v b = ∑ j, A (b i) j * v (Function.update b i j)

theorem ofPlay_local {M : Play k n r (Space k D)} (h : XG.Cyclic.Local M) :
    (ofPlay M).Local := by
  intro i x a
  let d : Fin k → ℕ := fun _ => D
  obtain ⟨A,hA⟩ := (inflate_iff i (asOp (M.U i x))).mp (h i x)
  apply (inflate_iff _ _).mpr
  refine ⟨(r : ℂ)⁻¹ • ∑ z : ZMod r, root (z * -a) • A ^ z.val,?_⟩
  change inflate d i _ = Fourier.cut (M.U i x) a
  simp only [inflate_smul,map_sum,map_pow,hA,Fourier.cut,d]

theorem toPlay_local {M : PVM k n r (Space k D)} (h : M.Local) :
    XG.Cyclic.Local M.toPlay := by
  intro i x
  choose A hA using fun a => (inflate_iff i (M.P i x a)).mp (h i x a)
  apply (inflate_iff i (asOp (M.toPlay.U i x))).mpr
  refine ⟨∑ a, root a • A a,?_⟩
  simp only [map_sum,inflate_smul,hA,asOp_U,weighted]

theorem local_iff (M : PVM k n r (Space k D)) :
    M.Local ↔ XG.Cyclic.Local M.toPlay :=
  ⟨toPlay_local,fun h => by simpa only [ofPlay_toPlay] using ofPlay_local h⟩

end PVM

variable (q : Table k m n) (t : Targets m r)

def PVMAtDim (D : ℕ) : Prop :=
  0 < D ∧ ∃ M : PVM k n r (Space k D), M.Local ∧ ∀ e, M.clause q t e = 1

theorem atDim_iff (D : ℕ) : AtDim q t D ↔ PVMAtDim q t D := by
  constructor
  · rintro ⟨hd,M,hL,hM⟩
    exact ⟨hd,PVM.ofPlay M, PVM.ofPlay_local hL,fun e => (PVM.clause_ofPlay M q t e).mpr (hM e)⟩
  · rintro ⟨hd,M,hL,hM⟩
    exact ⟨hd,M.toPlay,PVM.toPlay_local hL,fun e => (M.perfect_iff q t e).mp (hM e)⟩

theorem tensor_iff : TensorPerfect q t ↔ ∃ D, PVMAtDim q t D :=
  exists_congr (atDim_iff q t)

#print axioms PVM.ofPlay_local
#print axioms PVM.toPlay_local
#print axioms atDim_iff
end
end XG.Cyclic
