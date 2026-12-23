import CostModBound

/-! A bounded integral endomorphism onto a full-rank sublattice of the
kernel. Its restriction to the kernel is multiplication by a nonzero
minor. This handles the empty minor and rectangular systems as well. -/
namespace XG.Lat
open XG.RatPoly.Modular

/-- Uniform bound for all minors with at most N rows and entries of
absolute value at most 2^d, including determinants with a replaced column. -/
def minorSize (N d : ℕ) : ℕ := N.factorial * (2^d)^N

/-- Coordinate radius of a generating box for the integral kernel. -/
def radius (N d : ℕ) : ℕ := N * minorSize N d

noncomputable section
variable {N k d : ℕ} {I : Type} (A : Fin N → I → ℤ)
    (rows : Fin k ↪ I) (cols : Fin k ↪ Fin N)

/-- Evaluate the selected equations. -/
def selected : (Fin N → ℤ) →ₗ[ℤ] (Fin k → ℤ) where
  toFun x i := eval A x (rows i)
  map_add' x y := by
    funext i
    simp [eval,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext i
    simp [eval,Finset.mul_sum,mul_assoc]

/-- Insert the k pivot coordinates, putting zero at the other positions. -/
def place (cols : Fin k ↪ Fin N) : (Fin k → ℤ) →ₗ[ℤ] (Fin N → ℤ) where
  toFun y i := ∑ b, if cols b = i then y b else 0
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp
  map_smul' a y := by
    funext i
    simp [Finset.mul_sum,mul_ite]

theorem selected_place (y : Fin k → ℤ) :
    selected A rows (place cols y) = (submatrix A rows cols).mulVec y := by
  funext i
  calc
    _ = ∑ b, y b * A (cols b) (rows i) := by
      change ∑ j, (∑ b, if cols b = j then y b else 0) * A j (rows i) = _
      simp only [Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
      simp
    _ = _ := by
      change _ = ∑ b, A (cols b) (rows i) * y b
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem selected_single (j : Fin N) :
    selected A rows (Pi.single j 1) = fun a => A j (rows a) := by
  funext a
  change ∑ i, (Pi.single j 1 : Fin N → ℤ) i * A i (rows a) = _
  simp [Pi.single_apply,ite_mul]

theorem place_pivot (y : Fin k → ℤ) (b : Fin k) : place cols y (cols b) = y b := by
  change ∑ a, (if cols a = cols b then y a else 0) = _
  simp [cols.injective.eq_iff]

theorem place_nonpivot (y : Fin k → ℤ) {i : Fin N} (h : ¬∃ b, cols b = i) :
    place cols y i = 0 := by
  change ∑ a, (if cols a = i then y a else 0) = 0
  exact Finset.sum_eq_zero fun a _ => ite_eq_right (fun e => h ⟨a,e⟩)

/-- Cancel the selected rows by Cramer's rule, without dividing by the minor. -/
def project : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ) :=
  let B := submatrix A rows cols
  B.det • LinearMap.id - (place cols).comp (B.cramer.comp (selected A rows))

theorem project_apply (x : Fin N → ℤ) :
    project A rows cols x = (submatrix A rows cols).det • x -
      place cols ((submatrix A rows cols).cramer (selected A rows x)) := rfl

theorem project_kernel (h : Detects A rows) (x : Fin N → ℤ) :
    ∀ i, eval A (project A rows cols x) i = 0 := by
  apply h
  have he : selected A rows (project A rows cols x) = 0 := by
    rw [project_apply,map_sub,map_smul,selected_place,Matrix.mulVec_cramer,sub_self]
  exact fun a => congrFun he a

theorem project_on_kernel (x : Fin N → ℤ) (hx : ∀ i, eval A x i = 0) :
    project A rows cols x = (submatrix A rows cols).det • x := by
  have he : selected A rows x = 0 := funext fun a => hx (rows a)
  rw [project_apply,he,map_zero,map_zero,sub_zero]

theorem det_le_minorSize (hk : k ≤ N) (B : Matrix (Fin k) (Fin k) ℤ)
    (hB : ∀ i j, (B i j).natAbs ≤ 2 ^ d) :
    B.det.natAbs ≤ minorSize N d :=
  (det_bound _ _ hB).trans
    (Nat.mul_le_mul (Nat.factorial_le hk) (Nat.pow_le_pow_right (by positivity) hk))

theorem project_bound (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d) (j i : Fin N) :
    (project A rows cols (Pi.single j 1) i).natAbs ≤ minorSize N d := by
  let B := submatrix A rows cols
  have hk : k ≤ N := by simpa using Fintype.card_le_of_injective cols cols.injective
  have hb (a b : Fin k) : (B a b).natAbs ≤ 2 ^ d := ha (cols b) (rows a)
  rw [project_apply,selected_single,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
  by_cases h : ∃ b, cols b = i
  · obtain ⟨b,rfl⟩ := h
    rw [place_pivot,Matrix.cramer_apply]
    by_cases hj : cols b = j
    · subst j
      have hB : B.updateCol b (fun a => A (cols b) (rows a)) = B := by
        ext u v
        rw [Matrix.updateCol_apply]
        split
        · subst v
          rfl
        · rfl
      rw [ite_eq_left rfl,mul_one,hB,sub_self]
      exact Nat.zero_le _
    · rw [ite_eq_right hj,mul_zero,zero_sub,Int.natAbs_neg]
      apply det_le_minorSize hk
      intro u v
      rw [Matrix.updateCol_apply]
      split
      · exact ha j (rows u)
      · exact hb u v
  · rw [place_nonpivot cols _ h,sub_zero]
    split
    · rw [mul_one]
      exact det_le_minorSize hk B hb
    · rw [mul_zero]
      exact Nat.zero_le _

#print axioms project_kernel
#print axioms project_on_kernel
#print axioms project_bound
end
end XG.Lat
