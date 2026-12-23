import CycBlockDiag

/-! The self-adjoint involution exchanging the input component
and its image under the column of square roots. -/
namespace XG.Cyclic.Block
noncomputable section

variable {I : Type} [Fintype I] {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] (S : I → V →L[ℂ] V)

def row : Space I V →L[ℂ] V := ∑ a, (S a).comp (coord (some a))

theorem row_apply (x : Space I V) : row S x = ∑ a, S a (x (some a)) := by
  rw [row,sum_apply]
  rfl

def swap : Space I V →L[ℂ] Space I V :=
  fromRows fun i => match i with
  | none => row S
  | some a => coord (some a) + (S a).comp (coord none - row S)

@[simp] theorem swap_none (x : Space I V) : swap S x none = row S x := rfl
@[simp] theorem swap_some (x : Space I V) (a : I) :
    swap S x (some a) = x (some a) + S a (x none - row S x) := rfl

theorem row_swap (hu : (∑ a, S a * S a) = 1) (x : Space I V) :
    row S (swap S x) = x none := by
  have H := DFunLike.congr_fun hu (x none - row S x)
  simp only [sum_apply,mul_apply_eq_comp,one_apply_eq_self] at H
  rw [row_apply]
  simp only [swap_some,map_add,Finset.sum_add_distrib]
  rw [← row_apply,H,add_sub_cancel]

theorem swap_sq (hu : (∑ a, S a * S a) = 1) : swap S * swap S = 1 := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  cases i with
  | none => exact row_swap S hu x
  | some a =>
    simp only [mul_apply_eq_comp,one_apply_eq_self,swap_some,swap_none,row_swap S hu]
    rw [add_assoc,← map_add,sub_add_sub_cancel,sub_self,map_zero,add_zero]

theorem row_left (hs : ∀ a, Sym (S a)) (x : V) (y : Space I V) :
    ∑ a, inner ℂ (S a x) (y (some a)) = inner ℂ x (row S y) := by
  rw [row_apply,inner_sum]
  exact Finset.sum_congr rfl fun a _ => hs a x (y (some a))

theorem row_right (hs : ∀ a, Sym (S a)) (x : Space I V) (y : V) :
    ∑ a, inner ℂ (x (some a)) (S a y) = inner ℂ (row S x) y := by
  rw [row_apply,sum_inner]
  exact Finset.sum_congr rfl fun a _ => (hs a (x (some a)) y).symm

theorem swap_sym (hs : ∀ a, Sym (S a)) : Sym (swap S) := by
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_option,Fintype.sum_option]
  simp only [swap_none,swap_some,inner_add_left,inner_add_right,Finset.sum_add_distrib]
  rw [row_left S hs,row_right S hs,inner_sub_left,inner_sub_right]
  abel

theorem row_diag (A : V →L[ℂ] V) (h : ∀ a, Commute (S a) A) (x : Space I V) :
    row S (diag I A x) = A (row S x) := by
  rw [row_apply,row_apply,map_sum]
  exact Finset.sum_congr rfl fun a _ => DFunLike.congr_fun (h a).eq (x (some a))

theorem swap_commute (A : V →L[ℂ] V) (h : ∀ a, Commute (S a) A) :
    Commute (swap S) (diag I A) := by
  refine ContinuousLinearMap.ext fun x => PiLp.ext fun i => ?_
  cases i with
  | none => exact row_diag S A h x
  | some a =>
    simp only [mul_apply_eq_comp,swap_some,diag_apply,row_diag S A h,map_add]
    rw [← map_sub]
    exact congrArg (_ + ·) (DFunLike.congr_fun (h a).eq _)

variable [DecidableEq I]

@[simp] theorem row_embed (x : V) : row S (embed I x) = 0 := by
  simp [row_apply]

theorem swap_embed_none (x : V) : swap S (embed I x) none = 0 := by simp

theorem swap_embed_some (x : V) (a : I) :
    swap S (embed I x) (some a) = S a x := by simp

end
end XG.Cyclic.Block
