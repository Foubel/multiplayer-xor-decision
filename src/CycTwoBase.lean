import CycEffect
import PvmLargeModel

/-! Exact reindexing at modulus two. The binary convention labels +1 by
false and -1 by true. Both directions keep the space, state and operators. -/
namespace XG.Cyclic.Two
noncomputable section
open Binary.Large

variable {k m n : ℕ}

def bit : Bool ≃ ZMod 2 where
  toFun := Binary.bit
  invFun a := decide (a = 1)
  left_inv := by decide
  right_inv := by decide

@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl

def answers (k : ℕ) : (Fin k → Bool) ≃ (Fin k → ZMod 2) :=
  Equiv.piCongrRight fun _ => bit

@[simp] theorem answers_apply (a : Fin k → Bool) (i : Fin k) :
    answers k a i = bit (a i) := rfl

theorem sum_answers (a : Fin k → Bool) :
    (∑ i, answers k a i) = Binary.parity a := rfl

theorem sum_two {A : Type*} [AddCommMonoid A] (P : ZMod 2 → A) :
    ∑ a, P a = P (bit false) + P (bit true) := by
  rw [← bit.sum_comp,Fintype.sum_bool,add_comm]

/-- Joint probability tables transport the entire clause score. -/
theorem clause {f : (Fin k → Bool) → ℝ} {g : (Fin k → ZMod 2) → ℝ}
    (h : ∀ a, g (answers k a) = f a) (z : ZMod 2) :
    (∑ a, if (∑ i, a i) = z then g a else 0) =
      ∑ a, if Binary.parity a = z then f a else 0 := by
  rw [← (answers k).sum_comp]
  simp only [sum_answers,h]

theorem pair_of_idem {A : Type*} [Ring A] (P : Bool → A)
    (ht : P false + P true = 1) (hi : ∀ a, P a * P a = P a)
    (a b : ZMod 2) : P (bit.symm a) * P (bit.symm b) =
      if a = b then P (bit.symm a) else 0 := by
  have hf : P false * P true = 0 := by
    apply add_left_cancel (a := P false * P false)
    rw [← mul_add,ht,mul_one,add_zero,hi]
  have hg : P true * P false = 0 := by
    apply add_right_cancel (b := P true * P true)
    rw [← mul_add,ht,mul_one,zero_add,hi]
  obtain ⟨a,rfl⟩ := bit.surjective a
  obtain ⟨b,rfl⟩ := bit.surjective b
  simp only [Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  cases a <;> cases b <;> simp [hf,hg,hi]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem adjoint (M : Model k n V) (h : M.Projective)
    (i : Fin k) (x : Fin n) (b : Bool) (u v : V) :
    inner ℂ (M.P i x b u) v = inner ℂ u (M.P i x b v) := by
  have he : inner ℂ (M.P i x true u) (M.P i x false v) = 0 :=
    inner_eq_zero_symm.mp (h.orth i x v u)
  calc
    _ = inner ℂ (M.P i x b u) (M.P i x false v + M.P i x true v) := by rw [M.total]
    _ = inner ℂ (M.P i x false u + M.P i x true u) (M.P i x b v) := by
      cases b <;> rw [inner_add_right,inner_add_left,h.orth,he]
    _ = _ := by rw [M.total]

theorem model_total (M : Model k n V) (i : Fin k) (x : Fin n) :
    M.P i x false + M.P i x true = 1 :=
  ContinuousLinearMap.ext (M.total i x)

theorem expand_total (M : Model k n V) (i : Fin k) (x : Fin n) :
    ∑ a, M.P i x (bit.symm a) = 1 := by
  rw [sum_two,Equiv.symm_apply_apply,Equiv.symm_apply_apply,model_total]

def projective (M : Model k n V) (h : M.Projective) : PVM k n 2 V where
  ξ := M.ξ
  unit := M.unit
  P i x a := M.P i x (bit.symm a)
  pvm i x := {
    adj _ := adjoint M h i x _
    pair := pair_of_idem _ (model_total M i x)
      (fun b => ContinuousLinearMap.ext (h.idem i x b))
    unit := expand_total M i x }
  cross i j e x y _ _ := ContinuousLinearMap.ext (M.cross i j e x y _ _)

def positive (M : Model k n V) (h : M.Positive) : POVM k n 2 V where
  ξ := M.ξ
  unit := M.unit
  P i x a := M.P i x (bit.symm a)
  total := expand_total M
  adj i x _ := h.adj i x _
  pos i x _ := h.pos i x _
  cross i j e x y _ _ := ContinuousLinearMap.ext (M.cross i j e x y _ _)

def binary (M : POVM k n 2 V) : Model k n V where
  ξ := M.ξ
  unit := M.unit
  P i x b := M.P i x (bit b)
  total i x u := DFunLike.congr_fun ((sum_two (M.P i x)).symm.trans (M.total i x)) u
  cross i j e x y b c u := DFunLike.congr_fun (M.cross i j e x y (bit b) (bit c)).eq u

theorem binary_positive (M : POVM k n 2 V) : (binary M).Positive :=
  ⟨fun i x b => M.adj i x (bit b), fun i x b => M.pos i x (bit b)⟩

theorem binary_projective (M : PVM k n 2 V) : (binary M.effects).Projective where
  idem i x b u := by
    change (M.P i x (bit b) * M.P i x (bit b)) u = M.P i x (bit b) u
    rw [(M.pvm i x).pair,ite_eq_left rfl]
  orth i x u v := by
    change inner ℂ (M.P i x (bit false) u) (M.P i x (bit true) v) = 0
    rw [(M.pvm i x).adj, ← mul_apply_eq_comp, (M.pvm i x).pair,
      ite_eq_right (by decide : bit false ≠ bit true), zero_apply,
      inner_zero_right]

#print axioms projective
#print axioms positive
#print axioms binary_projective
end
end XG.Cyclic.Two
