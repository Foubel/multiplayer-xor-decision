import CycBinary
import CycDilation
import CycPvm
import CycSearchCode
import Pointed

/-! No assumption on the decision problem or the lifting theorem. r is
read in binary by the fixed-arity machine. The natural-number decision is
also uniform when both k and r vary. -/
namespace XG.Cyclic
universe u

variable {k m n r : ℕ} [NeZero r]

def Bounded (q : Table k m n) (t : Targets m r) : Prop :=
  ∃ d ≤ dim k m r, 0 < d ∧ ∃ M : Factor.Strategy k n r (fun _ => d),
    ∀ e, M.clause q t e = 1

theorem bounded_iff (q : Table k m n) (t : Targets m r) :
    Bounded q t ↔ Valid q t := by
  refine Iff.trans ?_ (tensor_valid q t)
  constructor
  · rintro ⟨d,_,hd⟩
    exact ⟨d,(Factor.atDim q t d).mpr hd⟩
  · intro h
    obtain ⟨d,hb,h'⟩ := (bounded_tensor q t).mp h
    exact ⟨d,hb,(Factor.atDim q t d).mp ((atDim_iff q t d).mpr h')⟩

theorem value_iff (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ) (hp : Law p) :
    (POVM.commutingValue.{u} q t p = 1 ↔ commutingValue.{u} q t p = 1) ∧
    (commutingValue.{u} q t p = 1 ↔ Factor.value q t p = 1) ∧
    (Factor.value q t p = 1 ↔ 1 ∈ Factor.outcomes q t p) ∧
    (1 ∈ Factor.outcomes q t p ↔ Factor.Perfect q t) ∧
    (Factor.Perfect q t ↔ Bounded q t) ∧
    (Bounded q t ↔ Valid q t) := by
  obtain ⟨a,b,c,d⟩ := Factor.certificate.{u} q t p hp (tensor_valid q t).mpr
  exact ⟨by rw [POVM.value_eq.{u,u}],a,b,c,d.trans (bounded_iff q t).symm,bounded_iff q t⟩

open Compile in
theorem main :
    Primrec₂ Grid.bound ∧ Pointed.Lifts Grid.bound ∧ Pointed.LatticeEquality Grid.bound ∧
    Primrec Code.decideCode ∧ Primrec (fun a : ℕ × ℕ × ℕ => dim a.1 a.2.1 a.2.2) ∧
    (∀ k l, (execute k l = true ↔ Language k l) ∧
      bitCost k l ≤ constant k * (l.length+2)^exponentTime k) ∧
    ∀ {k m n r : ℕ} [NeZero r] (hr : 2 ≤ r) (q : Table k m n) (t : Targets m r)
      (p : Fin m → ℝ) (hp : Law p),
      let l := (canonical q t (law_pos hp) hr).wire
      execute k l = Code.decideCode (Code.encodeGame q t) ∧
      (Code.decideCode (Code.encodeGame q t) = true ↔ POVM.commutingValue.{u} q t p = 1) ∧
      (POVM.commutingValue.{u} q t p = 1 ↔ Factor.Perfect q t) ∧
      (Factor.Perfect q t ↔ Bounded q t) ∧
      (Bounded q t ↔ LatticeTest q t (Grid.bound k 2)) ∧
      (LatticeTest q t (Grid.bound k 2) ↔ ModTest q t (RatPoly.degree k)) := by
  refine ⟨Grid.primrec_bound,Pointed.lifting,Pointed.latticeEquality,Code.code_primrec,
    primrec_dim,binary,?_⟩
  intro k m n r _ hr q t p hp
  obtain ⟨a,b,c,d,e,f⟩ := value_iff.{u} q t p hp
  have g := ((a.trans b).trans c).trans d
  have h := (machine_decision.{u} q t hr p hp).2.2.2.2.1
  exact ⟨h.trans ((fast_eq q t).trans (Code.code_decision q t hr).symm),
    (Code.code_valid q t hr).trans ((g.trans e).trans f).symm, g, e,
    f.trans (valid_lattice q t), (valid_lattice q t).symm.trans (valid_mod q t)⟩

#print axioms value_iff
#print axioms main
end XG.Cyclic
