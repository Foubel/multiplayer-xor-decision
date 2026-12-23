import Extended
import BareFixed
import BareStress
import SizeExtract

/-! Common interface. Uniform recursion on natural-number codes, and
a fixed, finite binary RAM program for each arity. All games have one
question per player in each clause, and a binary target. -/
namespace XG
universe u

open RatPoly.Compile in
theorem complete :
    Primrec₂ Grid.bound ∧ Pointed.Lifts Grid.bound ∧ Pointed.LatticeEquality Grid.bound ∧
    MW.Cofinal Grid.bound ∧ Primrec₂ Size.dim ∧ Primrec Size.extract ∧
    Computable Size.report ∧ Primrec Wire.decideCode ∧
    (∀ k l, (execute k l = true ↔ Language k l) ∧
       bitCost k l ≤ constant k * (l.length+2)^exponentTime k) ∧
    ∀ {k m n} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ) (hp : Law p),
      let l := (canonical q t (law_pos hp)).wire
      execute k l = Wire.decideCode (Wire.encodeGame q t) ∧
      (Wire.decideCode (Wire.encodeGame q t) = true ↔
        Binary.Large.Effect.commutingValue.{u} q t p = 1) ∧
      (Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
        Binary.Large.commutingValue.{u} q t p = 1) ∧
      (Binary.Large.commutingValue.{u} q t p = 1 ↔ Binary.Factor.Perfect q t) ∧
      (Binary.Factor.Perfect q t ↔ Size.Bounded q t) ∧
      (Size.Bounded q t ↔ LatticeTest q t (Grid.bound k 2)) ∧
      (LatticeTest q t (Grid.bound k 2) ↔ RatPoly.ModTest q t (RatPoly.degree k)) := by
  obtain ⟨a,_,_,b,c,_,h⟩ := main_results.{u}
  refine ⟨a,b,c,MW.cofinal,Size.primrec_dim,Size.primrec_extract,Size.computable_report,
    Size.code_primrec,binary,?_⟩
  intro k m n q t p hp
  obtain ⟨x,y,z,v⟩ := h q t p hp
  have hd := Size.bounded_perfect q t
  have ht := (RatPoly.decision_lattice q t).symm.trans (RatPoly.decision_spec q t)
  exact ⟨(machine_decision.{u} q t p hp).2.2.2.1, x, y, z, hd.symm, hd.trans v,
    ht.trans (RatPoly.valid_mod q t)⟩

#print axioms complete
end XG
