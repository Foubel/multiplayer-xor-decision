import PvmFactors

/-!
Le produit des opérateurs d'issues a pour matrice le produit tensoriel
des matrices locales. Le score peut donc être formulé uniquement avec
les coefficients de l'état et les matrices individuelles.
-/
namespace XG.Binary.Factor
noncomputable section

variable {k m n : ℕ} {d : Fin k → ℕ} (A : ∀ i, Mat (d i))

private def coeff (l : List (Fin k)) (a b : Idx d) : ℂ :=
  ∏ i, if i ∈ l then A i (a i) (b i) else if a i = b i then 1 else 0

private theorem coeff_zero {l : List (Fin k)} {i : Fin k} (h : i ∉ l) {a b : Idx d}
    (he : a i ≠ b i) : coeff A l a b = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [h,he]

private theorem coeff_nil (a b : Idx d) :
    coeff A [] a b = if a = b then 1 else 0 := by
  by_cases h : a = b
  · simp [coeff,h]
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact coeff_zero _ List.not_mem_nil hi

private theorem coeff_cons {l : List (Fin k)} {i : Fin k} (h : i ∉ l) (a b : Idx d) :
    coeff A (i::l) a b = A i (a i) (b i) * coeff A l (Function.update a i (b i)) b := by
  unfold coeff
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [List.mem_cons_self,ite_true,h,ite_false,Function.update_self,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have ne := (Finset.mem_erase.mp hj).1
  simp [ne]

private theorem list_coeff (v : Hilbert d) (l : List (Fin k)) (hl : l.Nodup) (a : Idx d) :
    ((l.map fun i => act i (A i)).prod v) a = ∑ b, coeff A l a b * v b := by
  induction l generalizing a with
  | nil =>
    simp [coeff_nil]
  | cons i l ih =>
    obtain ⟨h,hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,act_apply]
    simp_rw [ih hl, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (b i),coeff_cons A h,mul_assoc]
    · intro z _ hz
      have ne : Function.update a i z i ≠ b i := by rw [Function.update_self]; exact hz
      rw [coeff_zero _ h ne,zero_mul,mul_zero]
    · simp

theorem kronecker (v : Hilbert d) (a : Idx d) :
    (((List.finRange k).map fun i => act i (A i)).prod v) a =
      ∑ b : Idx d, (∏ i, A i (a i) (b i)) * v b := by
  rw [list_coeff A v _ (List.nodup_finRange k)]
  simp [coeff]

namespace Strategy
variable (M : Strategy k n d) (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

/-- Loi de Born sur les coefficients tensoriels. -/
def probability (j : Fin m) (r : Fin k → Bool) : ℝ :=
  ∑ a : Idx d, ‖∑ b : Idx d, (∏ i, (M.measure i (q i j)).P (r i) (a i) (b i)) * M.ξ b‖^2

def clause (j : Fin m) : ℝ :=
  ∑ r : Fin k → Bool, if parity r = t j then M.probability q j r else 0

def win : ℝ := ∑ j, p j * M.clause q t j

theorem probability_eq (j : Fin m) (r : Fin k → Bool) :
    M.probability q j r = M.toPVM.probability q j r := by
  unfold probability PVM.probability
  rw [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro a _
  exact congrArg (fun z : ℂ => ‖z‖^2)
    (kronecker (fun i => (M.measure i (q i j)).P (r i)) M.ξ a).symm

theorem clause_eq (j : Fin m) : M.clause q t j = M.toPVM.clause q t j := by
  simp only [clause,PVM.clause,M.probability_eq]

theorem win_eq : M.win q t p = M.toPVM.win q t p := by
  simp only [win,PVM.win,M.clause_eq]

end Strategy

#print axioms XG.Binary.Factor.kronecker
#print axioms XG.Binary.Factor.Strategy.win_eq
end
end XG.Binary.Factor
