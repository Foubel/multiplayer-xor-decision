import CostFeature
import CostGramDef

/-! Discrete expansion in one coordinate. The expansion over all
subsequences is only used in the proof. -/
namespace XG.RatPoly.Expansion
noncomputable section
open RightDiff
variable {G X : Type} [Group G] {s n : ℕ}

def op (θ : FreeGroup X →* G) : List X → (G → ℚ) → (G → ℚ)
  | [], P => P
  | a::r, P => op θ r (D (θ (FreeGroup.of a)) P)

theorem op_van (θ : FreeGroup X →* G) (l : List X) {P : G → ℚ} {d : ℕ}
    (hP : Van d P) : Van (d-l.length) (op θ l P) := by
  induction l generalizing P d with
  | nil => simpa [op] using hP
  | cons a r ih =>
    rw [op, List.length_cons, Nat.add_comm, ← Nat.sub_sub]
    apply ih
    cases d with
    | zero =>
      rw [Van] at hP
      rw [hP]
      simp only [Nat.zero_sub,Van]
      funext g
      simp [D]
    | succ d =>
      rw [Van] at hP
      exact hP _

theorem expand_all (θ : FreeGroup X →* G) (g : G) (l : List X) (P : G → ℚ) :
    P (g * θ (rpos l)) = (l.sublists'.map (fun r => op θ r P g)).sum := by
  induction l generalizing P with
  | nil => simp [op]
  | cons a l ih =>
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map,
      rpos_cons, map_mul, ← mul_assoc, ← ih]
    change _ = _ + (l.sublists'.map fun r => op θ r (D (θ (FreeGroup.of a)) P) g).sum
    rw [← ih, D]
    abel

theorem sum_patterns [Fintype (Pattern n s)]
    (l : List (List (Fin n))) (f : List (Fin n) → ℚ)
    (h : ∀ r : List (Fin n), s < r.length → f r = 0) :
    (l.map f).sum = ∑ r : Pattern n s, (l.count r.val : ℚ) * f r.val := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons,List.sum_cons,ih,List.count_cons,beq_iff_eq,
      Nat.cast_add,add_mul,Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    by_cases hu : u.length ≤ s
    · let j : Pattern n s := ⟨u,hu⟩
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro r _ hr
        have hne : u ≠ r.val := fun e => hr (Subtype.ext e.symm)
        simp [hne]
      · simp
    · rw [h _ (lt_of_not_ge hu)]
      refine (Finset.sum_eq_zero ?_).symm
      intro r _
      have hne : u ≠ r.val := fun e => hu (e.symm ▸ r.property)
      simp [hne]

theorem expand [Fintype (Pattern n s)] (θ : FreeGroup (Fin n) →* G) (g : G)
    (l : List (Fin n)) (P : G → ℚ) (hP : Van (s+1) P) :
    P (g * θ (rpos l)) =
      ∑ r : Pattern n s, (l.sublists'.count r.val : ℚ) * op θ r.val P g := by
  rw [expand_all θ g l P]
  refine sum_patterns (s := s) _ _ ?_
  intro r hr
  have H := op_van θ r hP
  rw [Nat.sub_eq_zero_of_le hr,Van] at H
  simp [H]

end
end XG.RatPoly.Expansion
