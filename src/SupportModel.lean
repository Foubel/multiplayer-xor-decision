import MainResults

/-! A probability law may have zero entries. The externally supplied mask
retains positive-weight clauses in their original order. Questions and
the Hilbert space of a strategy stay unchanged. -/
namespace XG.Support
universe u

variable {k m n : ℕ}

def Distribution (p : Fin m → ℝ) : Prop :=
  (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1

def Matches (p : Fin m → ℝ) (keep : Fin m → Bool) : Prop :=
  ∀ e, keep e = true ↔ 0 < p e

def indices (keep : Fin m → Bool) := (List.finRange m).filter keep

abbrev Idx (keep : Fin m → Bool) := Fin (indices keep).length

def incl (keep : Fin m → Bool) (j : Idx keep) : Fin m := (indices keep).get j

def questions (q : Table k m n) (keep : Fin m → Bool) :
    Table k (indices keep).length n := fun i j => q i (incl keep j)

def targets (t : Targets m) (keep : Fin m → Bool) :
    Targets (indices keep).length := fun j => t (incl keep j)

def weights (p : Fin m → ℝ) (keep : Fin m → Bool) :
    Idx keep → ℝ := fun j => p (incl keep j)

theorem ordered (keep : Fin m → Bool) : StrictMono (incl keep) := by
  intro i j h
  exact List.pairwise_iff_get.mp ((List.pairwise_lt_finRange m).filter keep) i j h

variable {p : Fin m → ℝ} {keep : Fin m → Bool}

theorem mem_range (e : Fin m) : e ∈ Set.range (incl keep) ↔ keep e = true := by
  change (∃ i, (indices keep).get i = e) ↔ _
  rw [← List.mem_iff_get,indices,List.mem_filter,and_iff_right (List.mem_finRange e)]

theorem positive_iff (hm : Matches p keep) (e : Fin m) :
    0 < p e ↔ ∃ j, incl keep j = e := (hm e).symm.trans (mem_range e).symm

theorem positive (hm : Matches p keep) (j : Idx keep) : 0 < weights p keep j :=
  (positive_iff hm _).mpr ⟨j,rfl⟩

theorem sum_eq (hp : Distribution p) (hm : Matches p keep)
    (f : Fin m → ℝ) (hf : ∀ i, p i = 0 → f i = 0) :
    ∑ i, f i = ∑ j : Idx keep, f (incl keep j) := by
  symm
  apply Fintype.sum_of_injective (incl keep) (ordered keep).injective _ _ _ (fun j => rfl)
  intro e he
  exact hf e (le_antisymm (le_of_not_gt (mt (positive_iff hm e).mp he)) (hp.1 _))

theorem law (hp : Distribution p) (hm : Matches p keep) : Law (weights p keep) :=
  ⟨positive hm, (sum_eq hp hm p (fun _ h => h)).symm.trans hp.2⟩

theorem nonempty (hp : Distribution p) (hm : Matches p keep) :
    0 < (indices keep).length := by
  have h := (law hp hm).2
  by_contra hn
  have : IsEmpty (Idx keep) := ⟨fun i => (Nat.not_lt.mpr (Nat.le_of_not_gt hn)) (Nat.zero_le _ |>.trans_lt i.isLt)⟩
  simp at h

variable (q : Table k m n) (t : Targets m)
open Binary.Large

theorem score_eq (hp : Distribution p) (hm : Matches p keep)
    (prob : (Fin k → Fin n) → (Fin k → Bool) → ℝ) :
    Model.score prob q t p =
      Model.score prob (questions q keep) (targets t keep) (weights p keep) := by
  unfold Model.score
  exact sum_eq hp hm _ (fun e he => by simp [he])

theorem effects (hp : Distribution p) (hm : Matches p keep) :
    Binary.Large.Effect.outcomes.{u} q t p =
      Binary.Large.Effect.outcomes.{u} (questions q keep) (targets t keep) (weights p keep) := by
  simp only [Binary.Large.Effect.outcomes,score_eq q t hp hm]

theorem value (hp : Distribution p) (hm : Matches p keep) :
    Binary.Large.Effect.commutingValue.{u} q t p =
      Binary.Large.Effect.commutingValue.{u}
        (questions q keep) (targets t keep) (weights p keep) :=
  congrArg sSup (effects.{u} q t hp hm)

theorem projective (hp : Distribution p) (hm : Matches p keep) :
    Binary.Large.outcomes.{u} q t p =
      Binary.Large.outcomes.{u} (questions q keep) (targets t keep) (weights p keep) := by
  simp only [Binary.Large.outcomes,score_eq q t hp hm]

theorem projectiveValue (hp : Distribution p) (hm : Matches p keep) :
    Binary.Large.commutingValue.{u} q t p =
      Binary.Large.commutingValue.{u} (questions q keep) (targets t keep) (weights p keep) :=
  congrArg sSup (projective.{u} q t hp hm)

open Binary.Factor

/-- Only clauses of positive probability need to be won by the local projectors. -/
def PerfectOn (p : Fin m → ℝ) : Prop :=
  ∃ d : Fin k → ℕ, (∀ i, 0 < d i) ∧ ∃ M : Strategy k n d, ∀ e, 0 < p e → M.clause q t e = 1

theorem clause_iff (hm : Matches p keep) {d : Fin k → ℕ} (M : Strategy k n d) :
    (∀ e, 0 < p e → M.clause q t e = 1) ↔
      ∀ j, M.clause (questions q keep) (targets t keep) j = 1 := by
  refine ⟨fun h j => h (incl keep j) (positive hm j),?_⟩
  intro h e he
  obtain ⟨j,rfl⟩ := (positive_iff hm e).mp he
  exact h j

theorem perfect_iff (hm : Matches p keep) :
    PerfectOn q t p ↔ Perfect (questions q keep) (targets t keep) := by
  simp only [PerfectOn,Perfect,clause_iff q t hm]

theorem win_eq (hp : Distribution p) (hm : Matches p keep)
    {d : Fin k → ℕ} (M : Strategy k n d) :
    M.win q t p = M.win (questions q keep) (targets t keep) (weights p keep) := by
  unfold Strategy.win
  exact sum_eq hp hm _ (fun e he => by simp [he])

theorem factors (hp : Distribution p) (hm : Matches p keep) :
    Binary.Factor.outcomes q t p =
      Binary.Factor.outcomes (questions q keep) (targets t keep) (weights p keep) := by
  simp only [Binary.Factor.outcomes,win_eq q t hp hm]

theorem factorValue (hp : Distribution p) (hm : Matches p keep) :
    Binary.Factor.value q t p =
      Binary.Factor.value (questions q keep) (targets t keep) (weights p keep) :=
  congrArg sSup (factors q t hp hm)

theorem subtable (hp : Distribution p) (hm : Matches p keep) :
    (Wire.decideCode (Wire.encodeGame (questions q keep) (targets t keep)) = true ↔
      Binary.Large.Effect.commutingValue.{u} q t p = 1) ∧
    (Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
      1 ∈ Binary.Large.Effect.outcomes.{u} q t p) ∧
    (Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
      Binary.Large.commutingValue.{u} q t p = 1) ∧
    (Binary.Large.commutingValue.{u} q t p = 1 ↔ PerfectOn q t p) := by
  rw [value q t hp hm,effects q t hp hm,projectiveValue q t hp hm,perfect_iff q t hm]
  exact XG.Effect.certificate.{u} _ _ _ (law hp hm)

theorem tensor (hp : Distribution p) (hm : Matches p keep) :
    (Binary.Large.commutingValue.{u} q t p = 1 ↔ Binary.Factor.value q t p = 1) ∧
    (Binary.Factor.value q t p = 1 ↔ 1 ∈ Binary.Factor.outcomes q t p) ∧
    (1 ∈ Binary.Factor.outcomes q t p ↔ PerfectOn q t p) := by
  rw [projectiveValue q t hp hm,factorValue q t hp hm,factors q t hp hm,perfect_iff q t hm]
  exact (Binary.Large.certificate.{u} _ _ _ (law hp hm)).2.2

/-- Existence in the mathematical model only. The algorithm takes a Boolean list. -/
theorem mask_exists (p : Fin m → ℝ) : ∃ keep, Matches p keep := by
  classical
  exact ⟨fun e => decide (0 < p e), fun e => decide_eq_true_iff⟩

theorem threshold (hp : Distribution p) :
    Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔ PerfectOn q t p := by
  obtain ⟨keep,hm⟩ := mask_exists p
  obtain ⟨_,_,a,b⟩ := subtable.{u} q t hp hm
  exact a.trans b

#print axioms ordered
#print axioms effects
#print axioms value
#print axioms subtable
#print axioms tensor
#print axioms threshold
end XG.Support
