import CayDef

/-! A reflection on a cyclic word cuts it into two separate palindromes,
with opposite signs. The target need not be commutative. -/
namespace XG.Cayley
variable {H : Type} [Group H]

theorem palindrome (u v : ℕ → H) (s n : ℕ)
    (h : ∀ i j : ℕ, i+j+1 = s+s+n → v i = u j) :
    ((List.range' s n).map fun i => u i * (v i)⁻¹).prod = 1 := by
  induction n using Nat.twoStepInduction generalizing s with
  | zero => simp
  | one => simp [List.range'_succ,h s s rfl]
  | more n ih _ =>
    have e : List.range' s (n+2) =
        s :: (List.range' (s+1) n ++ [s+1+n]) := by
      rw [List.range'_succ,← List.range'_append (m := n) (n := 1)]
      simp [List.range'_succ]
    rw [e,List.map_cons,List.map_append,List.prod_cons,List.prod_append,
        ih (s+1) (fun i j he => h i j (by omega)),List.map_singleton,List.prod_singleton,
        h s (s+1+n) (by omega),h (s+1+n) s (by omega)]
    simp [mul_assoc]

theorem cycle_cancel (u v : ℕ → H) (n b : ℕ) (hb : b < n)
    (h : ∀ i j : ℕ, i+j = b ∨ i+j = b+n → v i = u j) :
    ((List.range n).map fun i => u i * (v i)⁻¹).prod = 1 := by
  have e : List.range n = List.range' 0 (b+1) ++ List.range' (b+1) (n-(b+1)) := by
    have hl := List.range'_append (s := 0) (m := b+1) (n := n-(b+1)) (step := 1)
    rw [Nat.add_sub_of_le hb,one_mul,zero_add] at hl
    exact List.range_eq_range'.trans hl.symm
  rw [e,List.map_append,List.prod_append,
      palindrome _ _ _ _ (fun i j he => h i j (Or.inl (by omega))),
      palindrome _ _ _ _ (fun i j he => h i j (Or.inr (by omega))),one_mul]

end XG.Cayley
