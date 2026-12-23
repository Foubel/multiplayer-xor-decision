import CycPvmBase

/-! Exact symbolic sums of roots of unity. A vector in ℕ^r counts
occurrences of each phase. Equality of vectors is sufficient, though
not necessary, for equality of evaluated complex numbers. -/
namespace XG.Cyclic.Code

abbrev Phase (r : ℕ) := ZMod r → ℕ

namespace Phase
variable {r : ℕ} [NeZero r]

/-- A single power of the chosen root of unity. -/
def monomial (x : ZMod r) : Phase r := fun y => if y = x then 1 else 0

def amp : Option (ZMod r) → Phase r
  | none => 0
  | some x => monomial x

def conv (f g : Phase r) : Phase r := fun x => ∑ y, f y * g (x-y)

theorem conv_zero (f : Phase r) : conv f 0 = 0 := by
  funext x
  simp [conv]

def conj (f : Phase r) : Phase r := fun y => f (-y)

def product {k : ℕ} (f : Fin k → Phase r) : Phase r :=
  (List.finRange k).foldr (fun i z => conv (f i) z) (monomial 0)

noncomputable section

def eval (f : Phase r) : ℂ := ∑ x, (f x : ℂ) * root x

@[simp] theorem eval_zero : eval (0 : Phase r) = 0 := by simp [eval]

@[simp] theorem eval_monomial (x : ZMod r) : eval (monomial x) = root x := by
  simp [eval,monomial,ite_mul]

theorem eval_sum {α : Type} (s : Finset α) (f : α → Phase r) :
    eval (∑ i ∈ s, f i) = ∑ i ∈ s, eval (f i) := by
  simp only [eval,Finset.sum_apply,Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem eval_conv (f g : Phase r) : eval (conv f g) = eval f * eval g := by
  rw [eval,eval,eval,Finset.sum_mul]
  simp only [conv,Nat.cast_sum,Nat.cast_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ ?_
  intro x
  change _ = (f y : ℂ) * root y * ((g (x-y) : ℂ) * root (x-y))
  rw [show root x = root y * root (x-y) by rw [← root_add,add_sub_cancel]]
  ring

theorem eval_conj (f : Phase r) : eval (conj f) = star (eval f) := by
  rw [eval,eval,star_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro x
  have he : star (root (-x)) = root x := by
    change starRingEnd ℂ (ZMod.toCircle (-x) : ℂ) = (ZMod.toCircle x : ℂ)
    rw [← Circle.coe_inv_eq_conj,AddChar.map_neg_eq_inv,inv_inv]
  change (f (-x) : ℂ) * root x = star ((f (-x) : ℂ) * root (-x))
  rw [star_mul,he,star_natCast,mul_comm]

private theorem eval_prod_list {k : ℕ} (f : Fin k → Phase r) (l : List (Fin k)) :
    eval (l.foldr (fun i z => conv (f i) z) (monomial 0)) = (l.map (eval ∘ f)).prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp [eval_conv,ih]

theorem eval_product {k : ℕ} (f : Fin k → Phase r) :
    eval (product f) = ∏ i, eval (f i) := by
  rw [product,eval_prod_list]
  simpa [Function.comp_def] using (List.prod_toFinset (eval ∘ f) (List.nodup_finRange k)).symm

end
end Phase
end XG.Cyclic.Code
