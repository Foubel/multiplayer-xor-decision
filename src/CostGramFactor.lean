import CostGramDef

/- Count occurrences with multiplicity before distributing over the players. -/
namespace XG.RatPoly
namespace Gram

variable {k m n : ℕ}

theorem filtered_count (s : ℕ) [Fintype (Pattern n s)]
    (x : List (List (Fin n))) (f : List (Fin n) → ℕ) :
    ((x.filter (fun u => decide (u.length ≤ s))).map f).sum =
      ∑ u : Pattern n s, x.count u.val * f u.val := by
  induction x with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons]
    simp only [List.count_cons, beq_iff_eq, add_mul, Finset.sum_add_distrib, ← ih]
    by_cases h : a.length ≤ s
    · have he (u : Pattern n s) : (a = u.val) ↔ (⟨a,h⟩ : Pattern n s) = u :=
        ⟨fun h' => Subtype.ext h', fun h' => congrArg Subtype.val h'⟩
      simp [h, he, ite_mul, add_comm]
    · have he (u : Pattern n s) : a ≠ u.val := by
        rintro rfl
        exact h u.property
      simp [h, he]

theorem common_eq_sum (s : ℕ) [Fintype (Pattern n s)] (x y : List (Fin n)) :
    common s x y =
      ∑ u : Pattern n s, x.sublists'.count u.val * y.sublists'.count u.val := by
  unfold common short
  rw [filtered_count]
  apply Finset.sum_congr rfl
  intro u _
  rw [List.count_filter (by simpa using u.property)]

theorem factor (q : Table k m n) (s : ℕ) [Fintype (Pattern n s)] (j i : Ind k m s) :
    gram q s j i = ∑ u : Fin k → Pattern n s,
      feature q s u ((cols k m s).get j) * feature q s u ((cols k m s).get i) := by
  simp only [gram, weight, common_eq_sum, Nat.cast_prod, Nat.cast_sum, Nat.cast_mul]
  rw [Fintype.prod_sum (κ := fun _ : Fin k => Pattern n s)]
  simp only [feature, Finset.prod_mul_distrib]

end Gram
end XG.RatPoly
