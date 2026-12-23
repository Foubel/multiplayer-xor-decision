import CycPvmFourier
import CycPvmBorn

/-! Spectral observables and complete projective families are mutually
inverse descriptions of a strategy on the same complex space. -/
namespace XG.Cyclic.PVM
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {k m n r : ℕ} [NeZero r]

def ofPlay (M : Play k n r V) : PVM k n r V where
  ξ := M.v
  unit := M.unit
  P i x := Fourier.cut (M.U i x)
  pvm i x := Fourier.pvm _ (M.power i x)
  cross i j h x y := Fourier.commute _ (M.cross i j h x y)

omit [NeZero r] in
private theorem play_ext {M N : Play k n r V} (hv : M.v = N.v) (hU : M.U = N.U) :
    M = N := by
  cases M
  cases N
  cases hv
  cases hU
  rfl

@[simp] theorem toPlay_ofPlay (M : Play k n r V) : (ofPlay M).toPlay = M := by
  refine play_ext rfl ?_
  funext i x
  apply asOp_injective
  exact Fourier.recover _ (M.power i x)

theorem cut_U (M : PVM k n r V) (i : Fin k) (x : Fin n) (a : ZMod r) :
    Fourier.cut (M.toPlay.U i x) a = M.P i x a := by
  apply ContinuousLinearMap.ext
  intro v
  have he (b : ZMod r) :
      M.toPlay.U i x (M.P i x b v) = root b • M.P i x b v :=
    (M.pvm i x).weighted_project root b v
  rw [← (M.pvm i x).apply_sum v,map_sum]
  simp_rw [Fourier.on_eigen _ (he _)]
  rw [Fintype.sum_ite_eq,(M.pvm i x).apply_sum]

@[simp] theorem ofPlay_toPlay (M : PVM k n r V) : ofPlay M.toPlay = M := by
  refine PVM.ext rfl ?_
  funext i x a
  exact M.cut_U i x a

def equiv : PVM k n r V ≃ Play k n r V where
  toFun := toPlay
  invFun := ofPlay
  left_inv := ofPlay_toPlay
  right_inv := toPlay_ofPlay

theorem clause_ofPlay (M : Play k n r V) (q : Table k m n) (t : Targets m r)
    (e : Fin m) : (ofPlay M).clause q t e = 1 ↔
      M.joint q e M.v = root (t e) • M.v := by
  rw [perfect_iff,toPlay_ofPlay]
  rfl

#print axioms equiv
#print axioms clause_ofPlay
end
end XG.Cyclic.PVM
