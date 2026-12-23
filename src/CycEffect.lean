import CycDilationDef
import CycPvmBorn

/-! Ordinary positive measurements with a finite set of outcomes. Across
players all effects commute, including effects from different clauses. -/
namespace XG.Cyclic
noncomputable section

structure POVM (k n r : ℕ) [NeZero r] (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  ξ : V
  unit : ‖ξ‖ = 1
  P : Fin k → Fin n → ZMod r → V →L[ℂ] V
  total : ∀ i x, ∑ a, P i x a = 1
  adj : ∀ i x a, Sym (P i x a)
  pos : ∀ i x a, Good (P i x a)
  cross : ∀ i j, i ≠ j → ∀ x y a b, Commute (P i x a) (P j y b)

universe u v
variable {k m n r : ℕ} [NeZero r]
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem Projections.inner_re {I : Type*} [Fintype I] [DecidableEq I]
    {P : I → V →L[ℂ] V} (h : Projections P) (a : I) (x : V) :
    (inner ℂ x (P a x)).re = ‖P a x‖ ^ 2 := by
  have he : P a (P a x) = P a x := by
    change (P a * P a) x = P a x
    rw [h.pair,ite_eq_left rfl]
  have hi := h.adj a (x) (P a x)
  rw [he] at hi
  rw [← hi]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (P a x)

theorem Projections.good {I : Type*} [Fintype I] [DecidableEq I]
    {P : I → V →L[ℂ] V} (h : Projections P) (a : I) : Good (P a) :=
  fun x => (h.inner_re a x).symm ▸ sq_nonneg _

namespace POVM
variable (M : POVM k n r V)

def project (x : Fin k → Fin n) (a : Fin k → ZMod r) :=
  ((List.finRange k).map fun i => M.P i (x i) (a i)).prod

def probability (x : Fin k → Fin n) (a : Fin k → ZMod r) : ℝ :=
  (inner ℂ M.ξ (M.project x a M.ξ)).re

def pass (x : Fin k → Fin n) (z : ZMod r) : ℝ :=
  ∑ a : Fin k → ZMod r, if (∑ i, a i) = z then M.probability x a else 0

def win (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ) : ℝ :=
  ∑ e, p e * M.pass (fun i => q i e) (t e)

def outcomes (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ) : Set ℝ :=
  {z | ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : CompleteSpace V) (M : POVM k n r V), M.win q t p = z}

def commutingValue (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ) :=
  sSup (outcomes.{u} q t p)

theorem win_eq (N : POVM k n r W) (h : M.probability = N.probability) (q : Table k m n)
    (t : Targets m r) (p : Fin m → ℝ) : M.win q t p = N.win q t p := by
  simp only [win,pass,h]

end POVM

namespace PVM
variable (M : PVM k n r V)

def effects : POVM k n r V where
  ξ := M.ξ
  unit := M.unit
  P := M.P
  total i x := (M.pvm i x).unit
  adj i x := (M.pvm i x).adj
  pos i x := (M.pvm i x).good
  cross := M.cross

theorem effects_probability (q : Table k m n) (e : Fin m) (a : Fin k → ZMod r) :
    M.effects.probability (fun i => q i e) a = M.probability q e a :=
  (M.project_pvm (fun i => q i e) id Function.injective_id).inner_re a M.ξ

theorem effects_win (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ) :
    M.effects.win q t p = M.win q t p := by
  unfold POVM.win win
  apply Finset.sum_congr rfl
  intro e _
  rw [POVM.pass,clause]
  simp only [M.effects_probability q e]

end PVM

#print axioms PVM.effects_win
end
end XG.Cyclic
