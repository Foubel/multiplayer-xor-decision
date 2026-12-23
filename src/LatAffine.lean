import LatBound

/-! A bounded integral witness for a possibly rectangular affine system,
and an executable decision by finite search. The proof uses the homogeneous
endomorphism from LatBound and bounds the remaining Cramer correction. -/
namespace XG.Lat
open XG.RatPoly.Modular

variable {N k C d : ℕ} {I : Type}

private theorem rhs_bound (A : Fin N → I → ℤ) (b : I → ℤ)
    (rows : Fin k ↪ I) (cols : Fin k ↪ Fin N)
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d) (hb : ∀ i, (b i).natAbs ≤ 2 ^ d)
    (i : Fin N) :
    (place cols ((submatrix A rows cols).cramer (fun a => b (rows a))) i).natAbs ≤
      minorSize N d := by
  by_cases h : ∃ j, cols j = i
  · obtain ⟨j,rfl⟩ := h
    rw [place_pivot,Matrix.cramer_apply]
    have hk : k ≤ N := by simpa using Fintype.card_le_of_injective cols cols.injective
    apply det_le_minorSize hk
    intro u v
    rw [Matrix.updateCol_apply]
    split
    · exact hb (rows u)
    · exact ha (cols v) (rows u)
  · rw [place_nonpivot cols _ h]
    exact Nat.zero_le _

private theorem affine_remainder (P : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)) (D : ℤ)
    (x u : Fin N → ℤ) (hx : P x = D • x - u) :
    D • (x - P (fun j => x j / D)) = P (fun j => x j % D) + u := by
  let q := fun j => x j / D
  have he : x - D • q = (fun j => x j % D) := by
    funext j
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_eq_of_eq_add (Int.emod_add_mul_ediv _ _).symm
  rw [← he,map_sub,map_smul,hx,smul_sub,sub_right_comm (D • x) u,sub_add_cancel]

private theorem affine_bound (P : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)) {D : ℤ} (hD : D ≠ 0)
    (hP : ∀ j i, (P (Pi.single j 1) i).natAbs ≤ C)
    (x u : Fin N → ℤ) (hx : P x = D • x - u) (hu : ∀ i, (u i).natAbs ≤ C) (i : Fin N) :
    ((x - P (fun j => x j / D)) i).natAbs ≤ (N+1) * C := by
  have hr (j : Fin N) : (x j % D).natAbs ≤ D.natAbs := by
    have h := Int.emod_lt (x j) hD
    have h' := Int.emod_nonneg (x j) hD
    omega
  have hp := Int.natAbs_pos.mpr hD
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [← Int.natAbs_mul,← smul_eq_mul,← Pi.smul_apply,affine_remainder P D x u hx,
    Pi.add_apply,Nat.succ_mul,Nat.mul_add]
  refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_
    ((hu i).trans (Nat.le_mul_of_pos_left _ hp)))
  rw [expand,Finset.sum_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin N, D.natAbs * C := by
      apply Finset.sum_le_sum
      intro j _
      rw [Pi.smul_apply,smul_eq_mul,Int.natAbs_mul]
      exact Nat.mul_le_mul (hr j) (hP j i)
    _ = _ := by simp [Nat.mul_left_comm]

variable [Fintype I]

/-- A common bound for all integral affine systems with N variables and
the indicated entry bound, independent of the number of equations. -/
theorem affine_small (A : Fin N → I → ℤ) (b : I → ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d) (hb : ∀ i, (b i).natAbs ≤ 2 ^ d) :
    (∃ x : Fin N → ℤ, ∀ i, ∑ j, x j * A j i = b i) ↔
      (∃ x ∈ box N ((N+1) * minorSize N d), ∀ i, ∑ j, x j * A j i = b i) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨k,rows,cols,hD,hr⟩ := minor A
    let D := (submatrix A rows cols).det
    let P := project A rows cols
    let u := place cols ((submatrix A rows cols).cramer (fun a => b (rows a)))
    let q := fun j => x j / D
    have hsel : selected A rows x = fun a => b (rows a) := funext fun a => hx (rows a)
    have hP : P x = D • x - u := by
      rw [show P = project A rows cols from rfl,project_apply,hsel]
    refine ⟨x - P q,(mem_box _ _).mpr (affine_bound P hD (project_bound A rows cols ha)
      x u hP (rhs_bound A b rows cols ha hb)),?_⟩
    intro i
    have hp : ∑ j, P q j * A j i = 0 := project_kernel A rows cols hr q i
    simp only [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,hx i,hp,sub_zero]
  · rintro ⟨x,_,hx⟩
    exact ⟨x,hx⟩

theorem affine {N d : ℕ} (A : Fin N → I → ℤ) (b : I → ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d) (hb : ∀ i, (b i).natAbs ≤ 2 ^ d) :
    (∃ x : Fin N → ℤ, ∀ i, ∑ j, x j * A j i = b i) ↔
      (∃ x ∈ box N (radius (N+1) d), ∀ i, ∑ j, x j * A j i = b i) := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := (affine_small A b ha hb).mp h
    have hm : minorSize N d ≤ minorSize (N+1) d :=
      Nat.mul_le_mul (Nat.factorial_le (Nat.le_succ N))
        (Nat.pow_le_pow_right (by positivity) (Nat.le_succ N))
    exact ⟨x,(mem_box _ _).mpr fun i => ((mem_box _ _).mp hx i).trans
      (Nat.mul_le_mul_left _ hm),he⟩
  · rintro ⟨x,_,hx⟩
    exact ⟨x,hx⟩

/-- Search the smaller box. The entry bound is a parameter, not a proof. -/
def boundedSolutions (A : Fin N → I → ℤ) (b : I → ℤ) (d : ℕ) : Finset (Fin N → ℤ) :=
  (box N ((N+1) * minorSize N d)).filter fun x => ∀ i, ∑ j, x j * A j i = b i

def solvable (A : Fin N → I → ℤ) (b : I → ℤ) (d : ℕ) : Bool :=
  decide (boundedSolutions A b d).Nonempty

theorem mem_boundedSolutions (A : Fin N → I → ℤ) (b : I → ℤ) (d : ℕ) (x : Fin N → ℤ) :
    x ∈ boundedSolutions A b d ↔
      (∀ j, (x j).natAbs ≤ (N+1) * minorSize N d) ∧ ∀ i, ∑ j, x j * A j i = b i := by
  rw [boundedSolutions,Finset.mem_filter,mem_box]

theorem solvable_sound (A : Fin N → I → ℤ) (b : I → ℤ) (d : ℕ) (h : solvable A b d = true) :
    ∃ x : Fin N → ℤ, ∀ i, ∑ j, x j * A j i = b i := by
  obtain ⟨x,hx⟩ := of_decide_eq_true h
  exact ⟨x,((mem_boundedSolutions A b d x).mp hx).2⟩

theorem solvable_iff {N d : ℕ} (A : Fin N → I → ℤ) (b : I → ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ 2 ^ d) (hb : ∀ i, (b i).natAbs ≤ 2 ^ d) :
    solvable A b d = true ↔ ∃ x : Fin N → ℤ, ∀ i, ∑ j, x j * A j i = b i := by
  rw [solvable,decide_eq_true_iff,boundedSolutions,Finset.filter_nonempty_iff,
    ← affine_small A b ha hb]

/-- Compute a bound from the actual coefficients, including the right-hand side. -/
def affineExponent (A : Fin N → I → ℤ) (b : I → ℤ) : ℕ :=
  max (entryExponent A) (entryExponent (fun _ : Fin 1 => b))

theorem affineExponent_le_iff (A : Fin N → I → ℤ) (b : I → ℤ) (d : ℕ) :
    affineExponent A b ≤ d ↔
      (∀ i j, (A i j).natAbs ≤ 2 ^ d) ∧ (∀ i, (b i).natAbs ≤ 2 ^ d) := by
  simp [affineExponent,entryExponent_le_iff]

def affineSolvable (A : Fin N → I → ℤ) (b : I → ℤ) : Bool :=
  solvable A b (affineExponent A b)

theorem affineSolvable_iff (A : Fin N → I → ℤ) (b : I → ℤ) :
    affineSolvable A b = true ↔ ∃ x : Fin N → ℤ, ∀ i, ∑ j, x j * A j i = b i := by
  obtain ⟨ha,hb⟩ := (affineExponent_le_iff A b _).mp le_rfl
  exact solvable_iff A b ha hb

#print axioms affine_small
#print axioms affine
#print axioms mem_boundedSolutions
#print axioms solvable_sound
#print axioms solvable_iff
#print axioms affineSolvable_iff

end XG.Lat
