import CycPointLattice
import Pointed
import CycProof

/-! The normalized target test of Decision §1, starting at an arbitrary
actual base clause. The degree s corresponds to depth s+1. -/
namespace XG.Cyclic
noncomputable section

open Pointed (Away)
open Origin (deepAt exactAt)

variable {m n k r : ℕ} (q : Table k m n) (t : Targets m r) (o : Fin m)

def PointTest : Prop :=
  ∀ z ∈ exactAt q o, ∑ e : Away o, z e • (t e.val - t o) = 0

def PointTruncated (s : ℕ) : Prop :=
  ∀ z ∈ deepAt q o (s+1), ∑ e : Away o, z e • (t e.val - t o) = 0

theorem Origin.evaluate_image {A : Type*} [AddCommGroup A] (t : Fin m → A)
    (L : Set (Away o → ℤ)) :
    (∀ z ∈ Origin.extend o '' L, ∑ e, z e • t e = 0) ↔
      ∀ z ∈ L, ∑ e : Away o, z e • (t e.val - t o) = 0 := by
  constructor
  · intro h z hz
    rw [← Origin.pairing]
    exact h _ ⟨z,hz,rfl⟩
  · rintro h _ ⟨z,hz,rfl⟩
    rw [Origin.pairing]
    exact h _ hz

theorem valid_pointed (hk : 0 < k) : Valid q t ↔ PointTest q t o := by
  rw [PointTest,← Origin.evaluate_image o t (exactAt q o),← Origin.exact_image q o hk]
  constructor
  · rintro h _ ⟨w,hw,rfl⟩
    rw [← score_counts,h w hw]
    rfl
  · intro h w hw
    have H := h _ ⟨w,hw,rfl⟩
    rw [← score_counts] at H
    exact congrArg Multiplicative.ofAdd H

theorem truncated_pointed (hk : 0 < k) {s : ℕ} (hs : 1 ≤ s) :
    Truncated q t (s+1) ↔ PointTruncated q t o s := by
  rw [truncated_iff_lattice,LatticeTest,Origin.deep_image q o hk (Nat.succ_le_succ hs),
    Origin.evaluate_image]
  rfl

theorem Origin.exactAt_eq :
    exactAt q o = deepAt q o (RatPoly.degree k + 1) := by
  rw [RatPoly.degree_eq]
  exact Pointed.lattice_at o q

theorem pointTest_iff : PointTest q t o ↔ PointTruncated q t o (RatPoly.degree k) := by
  rw [PointTest,Origin.exactAt_eq]
  rfl

theorem valid_pointed_degree (hk : 0 < k) :
    Valid q t ↔ PointTruncated q t o (RatPoly.degree k) :=
  (valid_pointed q t o hk).trans (pointTest_iff q t o)

theorem pointTest_rebase (hk : 0 < k) (p : Fin m) :
    PointTest q t o ↔ PointTest q t p :=
  (valid_pointed q t o hk).symm.trans (valid_pointed q t p hk)

theorem pointTruncated_rebase (hk : 0 < k) (p : Fin m) {s : ℕ} (hs : 1 ≤ s) :
    PointTruncated q t o s ↔ PointTruncated q t p s :=
  (truncated_pointed q t o hk hs).symm.trans (truncated_pointed q t p hk hs)

variable [NeZero r]

theorem decision_pointed (hk : 0 < k) : decision q t = true ↔ PointTest q t o :=
  (decision_spec q t).trans (valid_pointed q t o hk)

theorem decision_pointed_degree (hk : 0 < k) :
    decision q t = true ↔ PointTruncated q t o (RatPoly.degree k) :=
  (decision_spec q t).trans (valid_pointed_degree q t o hk)

theorem fast_pointed_degree (hk : 0 < k) :
    fast q t = true ↔ PointTruncated q t o (RatPoly.degree k) :=
  (fast_spec q t).trans (valid_pointed_degree q t o hk)

theorem tensor_pointed (hk : 0 < k) : TensorPerfect q t ↔ PointTest q t o :=
  (tensor_valid q t).trans (valid_pointed q t o hk)

#print axioms valid_pointed
#print axioms truncated_pointed
#print axioms decision_pointed_degree
#print axioms tensor_pointed

end
end XG.Cyclic
