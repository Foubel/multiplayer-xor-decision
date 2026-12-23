import CostBoundsList
import CostGramDef
import CostMod

/-!
Le budget calculé sur les seules tailles de la table suffit à appliquer
le test de noyau à sa matrice de Gram. Les bornes intermédiaires portent
aussi sur les produits obtenus avant le traitement de tous les joueurs.
-/
namespace XG.RatPoly
variable {k m n : ℕ}

theorem length_cols (k m s : ℕ) : (cols k m s).length ≤ (m+1)^colDepth k s :=
  length_words _ _

theorem length_cols_pos (k m s : ℕ) : 0 < (cols k m s).length :=
  length_words_pos _ _

theorem card_ind (k m s : ℕ) : Fintype.card (Ind k m s) ≤ (m+1)^colDepth k s := by
  unfold Ind
  rw [Fintype.card_fin]
  exact length_cols _ _ _

theorem length_col {s : ℕ} (i : Ind k m s) :
    ((cols k m s).get i).length ≤ colDepth k s :=
  words_mem.mp (List.get_mem _ _)

theorem weight_partial (q : Table k m n) (s : ℕ) (x y : List (Fin m))
    (hx : x.length ≤ colDepth k s) (hy : y.length ≤ colDepth k s) (P : Finset (Fin k)) :
    (∏ i ∈ P, common s (x.map (q i)) (y.map (q i))) ≤ 2 ^ bits k s := by
  let d := colDepth k s
  calc
    _ ≤ ∏ _i ∈ P, 2^(d+d) := by
      exact Finset.prod_le_prod fun i _ =>
        common_le s _ _ (by rw [List.length_map]; exact hx) (by rw [List.length_map]; exact hy)
    _ = 2^((d+d)*P.card) := by rw [Finset.prod_const,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left _ (by simpa using P.card_le_univ))

theorem weight_le (q : Table k m n) (s : ℕ) (x y : List (Fin m))
    (hx : x.length ≤ colDepth k s) (hy : y.length ≤ colDepth k s) :
    weight q s x y ≤ 2 ^ bits k s :=
  weight_partial q s x y hx hy Finset.univ

theorem weight_pos (q : Table k m n) (s : ℕ) (x y : List (Fin m)) :
    0 < weight q s x y := by
  change 1 ≤ ∏ i : Fin k, common s (x.map (q i)) (y.map (q i))
  exact Finset.one_le_prod fun i _ => common_pos _ _ _

theorem gram_le (q : Table k m n) (s : ℕ) (j i : Ind k m s) :
    (gram q s j i).natAbs ≤ 2 ^ bits k s := by
  unfold gram
  rw [Int.natAbs_natCast]
  exact weight_le _ _ _ _ (length_col _) (length_col _)

theorem gram_pos (q : Table k m n) (s : ℕ) (j i : Ind k m s) :
    0 < gram q s j i := by
  unfold gram
  exact_mod_cast weight_pos q s ((cols k m s).get j) ((cols k m s).get i)

theorem card_le_budget (k m s : ℕ) :
    (Fintype.card (Ind k m s) + 2)^2 * (bits k s + 1) ≤ budget k m s :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right (card_ind k m s) 2) 2)

theorem bits_lt_budget (k m s : ℕ) : bits k s < budget k m s := by
  unfold budget
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem budget_pos (k m s : ℕ) : 0 < budget k m s :=
  lt_of_le_of_lt (Nat.zero_le _) (bits_lt_budget k m s)

theorem gram_lt_modulus (q : Table k m n) (s : ℕ) (j i : Ind k m s) :
    (gram q s j i).natAbs < 2 ^ budget k m s :=
  lt_of_le_of_lt (gram_le q s j i) (Nat.pow_lt_pow_right (by decide) (bits_lt_budget _ _ _))

theorem mod_test (q : Table k m n) (t : Targets m) (s : ℕ) :
    Test q t s ↔ ModTest q t s :=
  modular (gram q s) (labels k s t) (bits k s) (budget k m s) (gram_le q s)
    (card_le_budget k m s)

#print axioms XG.RatPoly.length_words
#print axioms XG.RatPoly.weight_le
#print axioms XG.RatPoly.mod_test

end XG.RatPoly
