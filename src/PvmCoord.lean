import PvmBridge

/-!
Matrice agissant sur un seul facteur d'un produit tensoriel fini en base
orthonormée. Les dimensions peuvent dépendre du joueur.
-/
namespace XG.Binary.Factor
noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {k n : ℕ}

abbrev Idx (d : Fin k → ℕ) := (i : Fin k) → Fin (d i)
abbrev Hilbert (d : Fin k → ℕ) := EuclideanSpace ℂ (Idx d)

variable {d : Fin k → ℕ}

def lin (i : Fin k) (A : Mat (d i)) : Hilbert d →ₗ[ℂ] Hilbert d where
  toFun v := WithLp.toLp 2 fun a => ∑ b, A (a i) b * v (Function.update a i b)
  map_add' v w := by
    ext a
    change ∑ b, A (a i) b * (v _ + w _) = (∑ b, A (a i) b * v _) + ∑ b, A (a i) b * w _
    simp only [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    ext a
    change ∑ b, A (a i) b * (c * v _) = c * ∑ b, A (a i) b * v _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def act (i : Fin k) (A : Mat (d i)) : Hilbert d →L[ℂ] Hilbert d :=
  LinearMap.toContinuousLinearMap (lin i A)

theorem act_apply (i : Fin k) (A : Mat (d i)) (v : Hilbert d) (a : Idx d) :
    act i A v a = ∑ b, A (a i) b * v (Function.update a i b) := rfl

theorem act_one (i : Fin k) (v : Hilbert d) : act i 1 v = v := by
  ext a
  simp [act_apply,Matrix.one_apply]

theorem act_add (i : Fin k) (A B : Mat (d i)) (v : Hilbert d) :
    act i (A+B) v = act i A v + act i B v := by
  ext a
  change act i (A+B) v a = act i A v a + act i B v a
  simp only [act_apply,Matrix.add_apply,add_mul,Finset.sum_add_distrib]

theorem act_mul (i : Fin k) (A B : Mat (d i)) (v : Hilbert d) :
    act i (A*B) v = act i A (act i B v) := by
  ext a
  simp only [act_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    Function.update_self,Function.update_idem,mul_assoc]
  rw [Finset.sum_comm]

theorem act_swap {i j : Fin k} (h : i ≠ j) (A : Mat (d i)) (B : Mat (d j))
    (v : Hilbert d) : act i A (act j B v) = act j B (act i A v) := by
  ext a
  simp only [act_apply,Finset.mul_sum,Function.update_of_ne h,Function.update_of_ne h.symm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [Function.update_comm h,mul_left_comm]

private theorem sum_switch (i : Fin k) (f : Idx d → Fin (d i) → ℂ) :
    ∑ a, ∑ b, f a b = ∑ a, ∑ b, f (Function.update a i b) (a i) := by
  let s : Idx d × Fin (d i) → Idx d × Fin (d i) :=
    fun p => (Function.update p.1 i p.2,p.1 i)
  have h : Function.Involutive s := by
    rintro ⟨a,b⟩
    simp [s]
  let e : (Idx d × Fin (d i)) ≃ (Idx d × Fin (d i)) := ⟨s,s,h,h⟩
  have E := Equiv.sum_comp e (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at E
  exact E.symm

theorem act_adjoint (i : Fin k) (A : Mat (d i)) (u v : Hilbert d) :
    inner ℂ (act i A u) v = inner ℂ u (act i A.conjTranspose v) := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,act_apply,map_sum,Finset.mul_sum,
    Finset.sum_mul,Matrix.conjTranspose_apply,map_mul,starRingEnd_apply]
  rw [sum_switch i]
  simp only [Function.update_idem,Function.update_self,Function.update_eq_self]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem act_injective (i : Fin k) (h : Nonempty (Idx d)) :
    Function.Injective (act (d := d) i) := by
  intro A B he
  ext x y
  obtain ⟨a⟩ := h
  let u := Function.update a i x
  let v : Hilbert d := EuclideanSpace.single (Function.update u i y) 1
  have H := congrArg (fun F : Hilbert d →L[ℂ] Hilbert d => F v u) he
  simp only [act_apply,v,EuclideanSpace.single,PiLp.single_apply,
    (Function.update_injective u i).eq_iff,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at H
  simpa [u] using H

end
end XG.Binary.Factor
