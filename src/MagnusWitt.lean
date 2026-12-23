import MagApply
import MagRewrite
import MagReflect

/-! Integral dimension subgroups of a free group in all degrees, and
the induced lower central topology for images of pointed tables. -/
namespace XG.MW
noncomputable section
open XG.Pointed

theorem weighted_elimination (N : ℕ) : GoodAt N 1 :=
  weighted rewrite_exists reflects N

theorem magnus_witt (X : Type) (n : ℕ) :
    delta (FreeGroup X) n = gamma (FreeGroup X) n :=
  compare rewrite_exists reflects X n

theorem cofinal : Cofinal Grid.bound :=
  cofinal_with magnus_witt

theorem section10 :
    ∀ k t, 2 ≤ t → t ≤ Grid.bound k t ∧
    ∀ (E : Type) (B : Fin k → Type) [Finite E] [∀ i, Finite (B i)]
      (q : Pointed.Table k E B),
      let H := (allReads q).range
      H ⊓ gamma (∀ i, FreeGroup (B i)) (Grid.bound k t) ≤ (gamma H t).map H.subtype :=
  fun k t ht => ⟨(cofinal k t ht).1,
    fun E B _ _ q => ((cofinal k t ht).2 E B q).1⟩

variable {k : ℕ} {E : Type} {B : Fin k → Type}
  [Finite E] [∀ i, Finite (B i)]

theorem lift_gamma (q : Pointed.Table k E B)
    (t : ℕ) (ht : 2 ≤ t) (w : FreeGroup E)
    (hw : ∀ i, read q i w ∈ gamma (FreeGroup (B i)) (Grid.bound k t)) :
    ∃ v ∈ gamma (FreeGroup E) t, ∀ i, read q i v = read q i w :=
  word_with magnus_witt q t ht w hw

theorem lattice_gamma [DecidableEq E] (q : Pointed.Table k E B) :
    Pointed.lattice (Pointed.exactWord q) =
      Pointed.lattice (fun w => ∀ i, read q i w ∈ gamma (FreeGroup (B i)) (Grid.bound k 2)) :=
  counts_with magnus_witt q

#print axioms magnus_witt
#print axioms section10
#print axioms lattice_gamma

end
end XG.MW
