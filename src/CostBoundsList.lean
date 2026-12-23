import CostMatrixDef
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Contrôle des listes et des sommes de multiplicités. Les sous-séquences
sont énumérées avec répétitions. La sous-séquence vide est toujours admise.
-/
namespace XG.RatPoly

theorem length_words_succ (m d : ℕ) :
    (words m (d+1)).length = m * (words m d).length + 1 := by
  simp only [words,List.length_cons,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate,List.length_finRange,smul_eq_mul]

theorem length_words (m d : ℕ) : (words m d).length ≤ (m+1)^d := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [length_words_succ,pow_succ',add_mul,one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left m ih)
      (Nat.one_le_pow _ _ (Nat.succ_pos m))

theorem length_words_pos (m d : ℕ) : 0 < (words m d).length := by
  cases d
  · simp [words]
  · rw [length_words_succ]; exact Nat.succ_pos _

theorem pow_le_length_words (m d : ℕ) : m^d ≤ (words m d).length := by
  induction d with
  | zero => simp [words]
  | succ d ih =>
    rw [length_words_succ,pow_succ']
    exact Nat.le_succ_of_le (Nat.mul_le_mul_left _ ih)

variable {X : Type}

theorem nil_mem_short (s : ℕ) (x : List X) : [] ∈ short s x := by
  simp [short,List.mem_sublists']

theorem length_short_pos (s : ℕ) (x : List X) : 0 < (short s x).length :=
  List.length_pos_of_mem (nil_mem_short s x)

theorem length_short (s : ℕ) (x : List X) : (short s x).length ≤ 2^x.length :=
  (List.length_filter_le _ _).trans_eq (List.length_sublists' x)

section Count
variable [BEq X]

theorem sum_count_le (u v : List X) :
    (u.map fun i => v.count i).sum ≤ u.length * v.length := by
  refine (List.sum_le_length_nsmul _ v.length ?_).trans_eq ?_
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    exact List.count_le_length
  · rw [List.length_map,smul_eq_mul]

theorem sum_count_mono {u v u' v' : List X} (hu : u.Sublist u') (hv : v.Sublist v') :
    (u.map fun i => v.count i).sum ≤ (u'.map fun i => v'.count i).sum := by
  have H := (hu.map (fun i => v.count i)).sum_le_sum (fun _ _ => Nat.zero_le _)
  exact H.trans (List.sum_le_sum fun i _ => hv.count_le i)

end Count

variable [DecidableEq X]

theorem common_pos (s : ℕ) (x y : List X) : 0 < common s x y := by
  have h := sum_count_mono (List.singleton_sublist.mpr (nil_mem_short s x))
    (List.singleton_sublist.mpr (nil_mem_short s y))
  exact lt_of_lt_of_le (by simp) h

theorem common_le_length (s : ℕ) (x y : List X) :
    common s x y ≤ 2^(x.length+y.length) := by
  rw [pow_add]
  exact (sum_count_le (short s x) (short s y)).trans (Nat.mul_le_mul (length_short _ _) (length_short _ _))

theorem common_le (s : ℕ) {d : ℕ} (x y : List X) (hx : x.length ≤ d) (hy : y.length ≤ d) :
    common s x y ≤ 2^(d+d) :=
  (common_le_length s x y).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add hx hy))

theorem common_partial_le (s : ℕ) {d : ℕ} (x y : List X)
    (hx : x.length ≤ d) (hy : y.length ≤ d)
    {u v : List (List X)} (hu : u.Sublist (short s x)) (hv : v.Sublist (short s y)) :
    (u.map fun i => v.count i).sum ≤ 2^(d+d) :=
  (sum_count_mono hu hv).trans (common_le s x y hx hy)

end XG.RatPoly
