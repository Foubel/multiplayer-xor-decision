import CycPointTest
import CycPointAlphabet

/-! The exact conventions of Decision §1. The source and target
basepoints are actual letters. Every player's alphabet is trimmed to
the used questions. The number of players must be positive. -/
namespace XG.Cyclic
noncomputable section

open Pointed (Away readAt)
open Origin (used)

variable {m n k r : ℕ} (q : Table k m n) (t : Targets m r) (o : Fin m)

/-- The subgroup of exponent vectors called O in Decision §1. -/
def obstruction : Set (Away o → ℤ) :=
  Pointed.lattice (fun w => ∀ i, readAt o (used q) i w = 1)

/-- The subgroup of exponent vectors called O_s in Decision §1. -/
def obstructionAt (s : ℕ) : Set (Away o → ℤ) :=
  Pointed.lattice (fun w => ∀ i, deep (s+1) (readAt o (used q) i w))

def normalized (t : Targets m r) (o : Fin m) (e : Away o) : ZMod r := t e.val - t o

theorem obstruction_exact :
    obstruction q o = obstructionAt q o (RatPoly.degree k) := by
  rw [obstruction,obstructionAt,← Origin.exact_used,← Origin.deep_used,Origin.exactAt_eq]

theorem obstruction_image (hk : 0 < k) :
    lattice (exactWord q) = Origin.extend o '' obstruction q o := by
  rw [obstruction,← Origin.exact_used,Origin.exact_image q o hk]

theorem obstructionAt_image (hk : 0 < k) {s : ℕ} (hs : 1 ≤ s) :
    lattice (deepWord q (s+1)) = Origin.extend o '' obstructionAt q o s := by
  rw [obstructionAt,← Origin.deep_used,Origin.deep_image q o hk (Nat.succ_le_succ hs)]

theorem valid_obstruction (hk : 0 < k) :
    Valid q t ↔ ∀ z ∈ obstruction q o, ∑ e, z e • normalized t o e = 0 := by
  rw [valid_pointed q t o hk,PointTest,Origin.exact_used]
  rfl

theorem valid_obstructionAt (hk : 0 < k) :
    Valid q t ↔ ∀ z ∈ obstructionAt q o (RatPoly.degree k),
      ∑ e, z e • normalized t o e = 0 := by
  rw [valid_obstruction q t o hk,obstruction_exact]

theorem truncated_obstructionAt (hk : 0 < k) {s : ℕ} (hs : 1 ≤ s) :
    Truncated q t (s+1) ↔ ∀ z ∈ obstructionAt q o s, ∑ e, z e • normalized t o e = 0 := by
  rw [truncated_pointed q t o hk hs,PointTruncated,Origin.deep_used]
  rfl

theorem obstruction_rebase (hk : 0 < k) (p : Fin m) :
    Origin.rebase o p '' obstruction q o = obstruction q p := by
  rw [obstruction,obstruction,← Origin.exact_used,← Origin.exact_used,Origin.rebase_exact q o p hk]

theorem obstructionAt_rebase (hk : 0 < k) (p : Fin m) {s : ℕ} (hs : 1 ≤ s) :
    Origin.rebase o p '' obstructionAt q o s = obstructionAt q p s := by
  rw [obstructionAt,obstructionAt,← Origin.deep_used,← Origin.deep_used,
    Origin.rebase_deep q o p hk (Nat.succ_le_succ hs)]

theorem valid_shift (hk : 0 < k) (c : ZMod r) :
    Valid q (fun e => t e + c) ↔ Valid q t := by
  cases m with
  | zero =>
    have H : (fun e => t e + c) = t := funext fun e => Fin.elim0 e
    rw [H]
  | succ m =>
    rw [valid_pointed q _ 0 hk,valid_pointed q t 0 hk]
    simp only [PointTest,add_sub_add_right_eq_sub]

variable [NeZero r]

theorem decision_obstruction (hk : 0 < k) :
    decision q t = true ↔ ∀ z ∈ obstruction q o, ∑ e, z e • normalized t o e = 0 :=
  (decision_spec q t).trans (valid_obstruction q t o hk)

theorem decision_obstructionAt (hk : 0 < k) :
    decision q t = true ↔ ∀ z ∈ obstructionAt q o (RatPoly.degree k),
      ∑ e, z e • normalized t o e = 0 :=
  (decision_spec q t).trans (valid_obstructionAt q t o hk)

theorem decision_shift (hk : 0 < k) (c : ZMod r) :
    decision q (fun e => t e + c) = decision q t := by
  apply Bool.eq_iff_iff.mpr
  rw [decision_spec,decision_spec,valid_shift q t hk]

/-- Joint statement with the two sets of exponents and the Boolean decision. -/
theorem pointed (hk : 0 < k) :
    obstruction q o = obstructionAt q o (RatPoly.degree k) ∧
    lattice (exactWord q) = Origin.extend o '' obstruction q o ∧
    (Valid q t ↔ ∀ z ∈ obstruction q o, ∑ e, z e • normalized t o e = 0) ∧
    (Valid q t ↔ ∀ z ∈ obstructionAt q o (RatPoly.degree k),
      ∑ e, z e • normalized t o e = 0) ∧
    (decision q t = true ↔ ∀ z ∈ obstructionAt q o (RatPoly.degree k),
      ∑ e, z e • normalized t o e = 0) :=
  ⟨obstruction_exact q o,obstruction_image q o hk,valid_obstruction q t o hk,
    valid_obstructionAt q t o hk,decision_obstructionAt q t o hk⟩

omit [NeZero r] in
/-- With no players a constant nonzero target passes the normalized
test but fails the unpointed one. This includes the single-clause case. -/
theorem no_players (q : Table 0 m n) (o : Fin m) (c : ZMod r) (hc : c ≠ 0) :
    PointTest q (fun _ => c) o ∧
      (∀ s, PointTruncated q (fun _ => c) o s) ∧ ¬ Valid q (fun _ => c) := by
  refine ⟨?_,?_,?_⟩
  · intro z _
    simp
  · intro _ z _
    simp
  · intro h
    have H := h (FreeGroup.of o) (fun i => Fin.elim0 i)
    apply hc
    simpa [score] using congrArg Multiplicative.toAdd H

#print axioms pointed
#print axioms decision_shift
#print axioms no_players

end
end XG.Cyclic
