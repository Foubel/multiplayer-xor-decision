import LatBoundProj

/-! Division applies to all coordinates in parallel. For P acting as D
on an integral vector x and x = Dq + r, the integral vector x - Pq
satisfies D(x - Pq) = Pr. The factor |D| cancels in the size estimate. -/
namespace XG.Lat
open XG.RatPoly.Modular

variable {N C d : ℕ} {I : Type}

theorem expand (P : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)) (x : Fin N → ℤ) :
    P x = ∑ j, x j • P (Pi.single j 1) := by
  have he : x = ∑ j, x j • (Pi.single j 1 : Fin N → ℤ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  exact (congrArg P he).trans (by simp only [map_sum,map_smul])

theorem remainder_eq (P : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)) (D : ℤ)
    (x : Fin N → ℤ) (hx : P x = D • x) :
    D • (x - P (fun j => x j / D)) = P (fun j => x j % D) := by
  let q := fun j => x j / D
  have he : x - D • q = (fun j => x j % D) := by
    funext j
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_eq_of_eq_add (Int.emod_add_mul_ediv _ _).symm
  rw [← he,map_sub,map_smul,hx,smul_sub]

theorem remainder_bound (P : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)) {D : ℤ} (hD : D ≠ 0)
    (hP : ∀ j i, (P (Pi.single j 1) i).natAbs ≤ C)
    (x : Fin N → ℤ) (hx : P x = D • x) (i : Fin N) :
    ((x - P (fun j => x j / D)) i).natAbs ≤ N * C := by
  have hr (j : Fin N) : (x j % D).natAbs ≤ D.natAbs := by
    have h := Int.emod_lt (x j) hD
    have h' := Int.emod_nonneg (x j) hD
    omega
  apply Nat.le_of_mul_le_mul_left _ (Int.natAbs_pos.mpr hD)
  rw [← Int.natAbs_mul,← smul_eq_mul,← Pi.smul_apply,remainder_eq P D x hx,expand,
    Finset.sum_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin N, D.natAbs * C := by
      apply Finset.sum_le_sum
      intro j _
      rw [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
      exact Nat.mul_le_mul (hr j) (hP j i)
    _ = _ := by simp [Nat.mul_left_comm]

/-- Every solution is a sum of one bounded solution and a linear
combination of N bounded solutions. The N solutions are chosen once per
matrix, independently of the solution being decomposed. -/
theorem decompose [Fintype I] (A : Fin N → I → ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d) :
    ∃ (g : Fin N → Fin N → ℤ) (D : ℤ), D ≠ 0 ∧
      (∀ j, (∀ i, eval A (g j) i = 0) ∧ ∀ i, (g j i).natAbs ≤ minorSize N d) ∧
      ∀ x : Fin N → ℤ, (∀ i, eval A x i = 0) →
        ∃ y : Fin N → ℤ, (∀ i, eval A y i = 0) ∧
          (∀ i, (y i).natAbs ≤ radius N d) ∧ x = y + ∑ j, (x j / D) • g j := by
  obtain ⟨k,rows,cols,hD,hr⟩ := minor A
  let D := (submatrix A rows cols).det
  let P := project A rows cols
  refine ⟨fun j => P (Pi.single j 1), D, hD, fun j =>
    ⟨project_kernel A rows cols hr _, project_bound A rows cols ha j⟩, ?_⟩
  intro x hx
  let q := fun j => x j / D
  refine ⟨x - P q,?_,remainder_bound P hD (project_bound A rows cols ha) x
    (project_on_kernel A rows cols x hx),?_⟩
  · intro i
    have hp : eval A (P q) i = 0 := project_kernel A rows cols hr _ i
    change ∑ j, (x j - P q j) * A j i = 0
    simp only [sub_mul,Finset.sum_sub_distrib]
    exact (congrArg₂ (· - ·) (hx i) hp).trans (sub_zero _)
  · change x = (x - P q) + ∑ j, q j • P (Pi.single j 1)
    rw [← expand,sub_add_cancel]

#print axioms remainder_bound
#print axioms decompose

end XG.Lat
