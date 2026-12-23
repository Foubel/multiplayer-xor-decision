import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Sélection du mineur adaptée de Decision4, Xor4/Minor.lean, par Foubel
(Apache-2.0). La propriété de détection est formulée directement sur les
équations d'un noyau entier. Le mineur peut être de taille nulle.
-/
namespace XG.RatPoly.Modular
noncomputable section

variable {I J : Type}

private theorem selectFamily [Fintype I] {V : Type} [AddCommGroup V] [Module ℚ V]
    (w : I → V) :
    ∃ (k : ℕ) (a : Fin k ↪ I),
      Submodule.span ℚ (Set.range (w ∘ a)) = Submodule.span ℚ (Set.range w) ∧
      LinearIndependent ℚ (w ∘ a) := by
  classical
  obtain ⟨K,f,hf,hs,hi⟩ := exists_linearIndependent' ℚ w
  let _ : Fintype K := Fintype.ofInjective f hf
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K,⟨f ∘ e,hf.comp e.injective⟩,?_,hi.comp e e.injective⟩
  exact (congrArg (Submodule.span ℚ) (e.surjective.range_comp (w ∘ f))).trans hs

variable [Fintype J] (A : J → I → ℤ)

def eval (x : J → ℤ) (i : I) := ∑ j, x j * A j i

def submatrix {k : ℕ} (rows : Fin k ↪ I) (cols : Fin k ↪ J) :
    Matrix (Fin k) (Fin k) ℤ :=
  Matrix.of fun i j => A (cols j) (rows i)

def Detects {k : ℕ} (rows : Fin k ↪ I) : Prop :=
  ∀ x : J → ℤ, (∀ a, eval A x (rows a) = 0) → ∀ i, eval A x i = 0

private theorem rows_detect {k : ℕ} (rows : Fin k ↪ I)
    (hs : Submodule.span ℚ (Set.range ((fun i j => (A j i : ℚ)) ∘ rows)) =
       Submodule.span ℚ (Set.range (fun i j => (A j i : ℚ)))) :
    Detects A rows := by
  intro x hx
  let R : I → J → ℚ := fun i j => A j i
  let L : (J → ℚ) →ₗ[ℚ] ℚ := ∑ j, (x j : ℚ) • LinearMap.proj j
  have he (i : I) : L (R i) = (eval A x i : ℚ) := by
    simp [L,R,eval,LinearMap.sum_apply]
  have hker : Submodule.span ℚ (Set.range (R ∘ rows)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change L (R (rows a)) = 0
    rw [he,hx,Int.cast_zero]
  change Submodule.span ℚ (Set.range (R ∘ rows)) = Submodule.span ℚ (Set.range R) at hs
  rw [hs] at hker
  intro i
  have h : L (R i) = 0 := LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨i,rfl⟩))
  simpa [he] using h

/-- Une famille de lignes détectant le noyau et de même taille qu'une
famille de colonnes indépendantes sur ces lignes. -/
theorem minor [Fintype I] :
    ∃ (k : ℕ) (rows : Fin k ↪ I) (cols : Fin k ↪ J),
      (submatrix A rows cols).det ≠ 0 ∧ Detects A rows := by
  let R : I → J → ℚ := fun i j => A j i
  obtain ⟨k,rows,hs,hi⟩ := selectFamily R
  let T : Matrix (Fin k) J ℚ := Matrix.of (R ∘ rows)
  have he : T.rank = k := by
    rw [LinearIndependent.rank_matrix (M := T) hi,Fintype.card_fin]
  obtain ⟨m,cols,hs',hi'⟩ := selectFamily T.col
  have hm : m = k := by
    rw [← he,T.rank_eq_finrank_span_cols,← hs',finrank_span_eq_card hi',Fintype.card_fin]
  subst m
  refine ⟨k,rows,cols,?_,rows_detect A rows hs⟩
  let B := submatrix A rows cols
  have hu : IsUnit (B.map (fun z => (z : ℚ))) := Matrix.linearIndependent_col_iff_isUnit.mp hi'
  have hdet : (B.det : ℚ) ≠ 0 := by
    rw [Int.cast_det]
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mp hu).ne_zero
  exact fun h => hdet (by rw [show B.det = 0 from h,Int.cast_zero])

/-- La matrice adjointe donne un vecteur entier soutenu sur les colonnes
choisies, dont les valeurs aux lignes choisies sont le déterminant fois y. -/
theorem cramer {k : ℕ} (rows : Fin k ↪ I) (cols : Fin k ↪ J) (y : Fin k → ℤ) :
    ∃ z : J → ℤ, ∀ i, eval A z (rows i) = (submatrix A rows cols).det * y i := by
  classical
  let B := submatrix A rows cols
  let v := B.adjugate.mulVec y
  let z (j : J) := ∑ a, if cols a = j then v a else 0
  refine ⟨z,fun i => ?_⟩
  have he : B.mulVec v = B.det • y := by
    unfold v
    rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  calc
    _ = ∑ a, v a * A (cols a) (rows i) := by
      unfold eval z
      simp only [Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
      simp
    _ = B.mulVec v i := by
      change _ = ∑ a, A (cols a) (rows i) * v a
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [he]; rfl

#print axioms XG.RatPoly.Modular.minor
#print axioms XG.RatPoly.Modular.cramer
end
end XG.RatPoly.Modular
