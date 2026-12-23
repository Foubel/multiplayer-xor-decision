import AugTest
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
Les tagLinear sont codées dans l'algèbre du monoïde des multi-ensembles,
sur ℚ. L'injectivité du module divisible de polynômes permet d'étendre
l'application qui associe une variable à chaque élément d'une base.
Les coefficients de la relation testée sont toujours entiers.
-/

namespace XG.Aug
noncomputable section

variable {ι κ : Type}

abbrev Poly (ι : Type) := AddMonoidAlgebra ℚ (Multiset ι)

def label (s : Multiset ι) : Poly ι := AddMonoidAlgebra.single s 1

@[simp] theorem label_zero : label (0 : Multiset ι) = 1 :=
  AddMonoidAlgebra.one_def.symm

theorem label_cons (i : ι) (s : Multiset ι) :
    label (i ::ₘ s) = label {i} * label s := by
  rw [label, label, label, AddMonoidAlgebra.single_mul_single, mul_one, Multiset.singleton_add]

def pick (s : Multiset ι) : Poly ι →ₗ[ℤ] ℚ :=
  (Finsupp.lapply s).comp AddMonoidAlgebra.coeffAddEquiv.toIntLinearEquiv.toLinearMap

theorem pick_apply (s : Multiset ι) (p : Poly ι) : pick s p = p.coeff s := rfl

@[simp] theorem pick_label (s : Multiset ι) : pick s (label s) = 1 := by
  rw [pick_apply, label, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

theorem pick_other {s t : Multiset ι} (h : s ≠ t) : pick s (label t) = 0 := by
  rw [pick_apply, label, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h]

theorem pick_factorial (n : ℕ) (s t : Multiset ι) :
    pick s (n.factorial * label t) = (n.factorial : ℚ) * pick s (label t) := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem pick_factorial_ne_zero (n : ℕ) (s : Multiset ι) :
    pick s (n.factorial * label s) ≠ 0 := by
  rw [pick_factorial, pick_label, mul_one]
  exact_mod_cast Nat.factorial_ne_zero n

theorem poly_injective (ι : Type) : Module.Injective ℤ (Poly ι) := by
  let : DivisibleBy (Poly ι) ℤ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn x
    refine ⟨(n : ℚ)⁻¹ • x, ?_⟩
    change n • ((n : ℚ)⁻¹ • x) = x
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn),
      one_smul])
  exact (Module.Baer.of_divisible (Poly ι)).injective

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

def tagLinear (b : Module.Basis ι ℤ M) : M →ₗ[ℤ] Poly ι :=
  b.constr ℤ (fun i => label {i})

@[simp] theorem tagLinear_basis (b : Module.Basis ι ℤ M) (i : ι) :
    tagLinear b (b i) = label {i} :=
  Module.Basis.constr_basis b ℤ _ i

theorem extend_tagLinear (b : Module.Basis ι ℤ M)
    (j : M →ₗ[ℤ] N) (hj : Function.Injective j) :
    ∃ μ : N →ₗ[ℤ] Poly ι, ∀ x, μ (j x) = tagLinear b x := by
  let := poly_injective ι
  exact Module.Injective.out j hj (tagLinear b)

theorem independent_by (v : κ → M) (f : κ → M →ₗ[ℤ] ℚ)
    (hd : ∀ i, f i (v i) ≠ 0) (ho : ∀ i j, i ≠ j → f i (v j) = 0) :
    LinearIndependent ℤ v := by
  rw [linearIndependent_iff']
  intro s g he i hi
  have h := congrArg (f i) he
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi (by
    intro j _ hji
    rw [map_smul, ho i j hji.symm, smul_zero]), map_smul, zsmul_eq_mul] at h
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (hd i))

end
end XG.Aug
