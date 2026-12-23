import Consequences
import FiniteLift

/-! This module proves all the game consequences from the one algebraic
statement. It also proves a strictly local form which requires no bound
or effective construction as an input to the search. -/
namespace XG

def LocalTruncation : Prop := ∀ {k m n} (q : Table k m n) (t : Targets m),
  Valid q t → ∃ s, 0 < s ∧ Truncated q t s

theorem LocalTruncation.detect (h : LocalTruncation) : FiniteDetection := by
  intro k m n q t hv
  obtain ⟨s,hs,hh⟩ := h q t hv
  exact FinDet.of_truncated q t s hs hh

theorem Lifts.localTruncation {N} (h : Lifts N) : LocalTruncation := by
  intro k m n q t hv
  exact ⟨N k 2, lt_of_lt_of_le (by decide : 0 < 2) (h.1 k 2 le_rfl),
    (valid_of_lattices q t h.lattices).mp hv⟩

theorem Lifts.total {N} (h : Lifts N) : Search.Total :=
  Sufficient.total (FiniteDetection.sufficient (LocalTruncation.detect (Lifts.localTruncation h)))

def decisionFrom {N} (h : Lifts N) : Algorithm :=
  Search.algorithm h.total

theorem bridge {N} (h : Lifts N) :
    LatticeEquality N ∧ FiniteRealization ∧ Decides (decisionFrom h) :=
  ⟨h.lattices, Search.realize h.total, Search.correct h.total⟩

theorem exact_threshold {k m n : ℕ} (q : Table k m n) (t : Targets m)
    (p : Fin m → ℝ) (hp : Law p) (h : LocalTruncation) :
    (commutingValue q t p = 1 ↔ Valid q t) ∧ (Valid q t ↔ TensorPerfect q t) := by
  have H (hv : Valid q t) : TensorPerfect q t := by
    obtain ⟨d,hd⟩ := FiniteDetection.sufficient (LocalTruncation.detect h) q t hv
    exact Tensor.of_witness q t hd
  exact ⟨⟨value_to_valid q t p hp,tensor_to_value q t p hp ∘ H⟩,
         ⟨H,value_to_valid q t p hp ∘ tensor_to_value q t p hp⟩⟩

theorem test_threshold {k m n : ℕ} (q : Table k m n) (t : Targets m)
    (p : Fin m → ℝ) (hp : Law p) {N} (h : Lifts N) :
    (decisionFrom h q t = true ↔ commutingValue q t p = 1) ∧
    (commutingValue q t p = 1 ↔ LatticeTest q t (N k 2)) ∧
    (LatticeTest q t (N k 2) ↔ TensorPerfect q t) := by
  obtain ⟨c,d⟩ := exact_threshold q t p hp  (Lifts.localTruncation h)
  have ht := (valid_of_lattices q t h.lattices).trans (truncated_iff_lattice q t _)
  exact ⟨((bridge h).2.2 q t p hp).1,c.trans ht,ht.symm.trans d⟩

#print axioms bridge
#print axioms test_threshold
end XG
