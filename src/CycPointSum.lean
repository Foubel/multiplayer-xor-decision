import CycPointWord

/-! A coordinate-free description of the lattice after restoring the
missing base clause. The pairing is natural for every additive group. -/
namespace XG.Cyclic.Origin
noncomputable section

open Pointed (Away)

variable {m : ℕ} (o : Fin m)

def zeroSum (m : ℕ) : AddSubgroup (Fin m → ℤ) where
  carrier := {x | ∑ e, x e = 0}
  add_mem' {x y} hx hy := by
    change ∑ e, (x + y) e = 0
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) hx hy).trans (zero_add _)
  zero_mem' := by change ∑ e : Fin m, (0 : ℤ) = 0; simp
  neg_mem' {x} hx := by
    change ∑ e, (-x) e = 0
    simp only [Pi.neg_apply,Finset.sum_neg_distrib]
    exact (congrArg Neg.neg hx).trans neg_zero

def extend (o : Fin m) : (Away o → ℤ) →+ (Fin m → ℤ) where
  toFun z e := if h : e = o then -(∑ x, z x) else z ⟨e,h⟩
  map_zero' := by
    funext e
    simp
  map_add' x y := by
    funext e
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    split <;> simp [add_comm]

@[simp] theorem extend_self (z : Away o → ℤ) : extend o z o = -(∑ e, z e) := by
  simp [extend]

@[simp] theorem extend_away (z : Away o → ℤ) (e : Away o) : extend o z e.val = z e := by
  simp [extend,e.property]

theorem extend_zero (z : Away o → ℤ) : ∑ e, extend o z e = 0 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ o]
  simp

theorem extend_restrict {z : Fin m → ℤ} (hz : ∑ e, z e = 0) :
    extend o (fun e => z e.val) = z := by
  funext e
  by_cases h : e = o
  · subst e
    rw [extend_self]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ o] at hz
    exact (eq_neg_of_add_eq_zero_left hz).symm
  · exact extend_away o (fun e => z e.val) ⟨e,h⟩

theorem extend_injective : Function.Injective (extend o) := by
  intro z y h
  funext e
  rw [← extend_away o z e,h,extend_away]

def extendEquiv : (Away o → ℤ) ≃+ zeroSum m where
  toFun z := ⟨extend o z,extend_zero o z⟩
  invFun z e := z.val e.val
  left_inv z := funext (extend_away o z)
  right_inv z := Subtype.ext (extend_restrict o (show ∑ e, z.val e = 0 from z.property))
  map_add' x y := Subtype.ext (map_add (extend o) x y)

theorem insert_exponents (w : FreeGroup (Away o)) :
    (exponents _ (insert o w)).toAdd = extend o (exponents _ w).toAdd := by
  have H : ∑ e, (exponents _ (insert o w)).toAdd e = 0 := by
    rw [← weight_sum,weight_insert]
    rfl
  rw [← extend_restrict o H]
  simp only [insert_count]

theorem remove_exponents {w : FreeGroup (Fin m)} (h : weight m w = 1) :
    extend o (exponents _ (remove o w)).toAdd = (exponents _ w).toAdd := by
  have H : ∑ e, (exponents _ w).toAdd e = 0 := by rw [← weight_sum,h]; rfl
  rw [show (exponents _ (remove o w)).toAdd =
      (fun e : Away o => (exponents _ w).toAdd e.val) from funext (remove_count o w)]
  exact extend_restrict o H

theorem pairing {A : Type*} [AddCommGroup A] (t : Fin m → A) (z : Away o → ℤ) :
    ∑ e, extend o z e • t e = ∑ e : Away o, z e • (t e.val - t o) := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ o]
  simp only [extend_self,extend_away,neg_smul,Finset.sum_smul,smul_sub,Finset.sum_sub_distrib]
  rw [add_comm,sub_eq_add_neg]

end
end XG.Cyclic.Origin
