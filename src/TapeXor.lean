import TapeDecision
import BinaryResults
import CycMain
import CycSearchReport

/-! All arities use a single Turing machine. A natural number on
the input tape encodes an explicit finite table. -/
namespace XG.Tape
open Turing
universe u

theorem binary :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
      (∀ a, (TM0.eval M (word a)).map answer = Part.some (Wire.decideCode a)) ∧
      ∀ {k m n} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ), Law p →
        let out := TM0.eval M (word (Wire.encodeGame q t))
        (out = Part.some (ListBlank.mk (word 1)) ↔ Binary.Large.Effect.commutingValue.{u} q t p = 1) ∧
        (out = Part.some (ListBlank.mk (word 0)) ↔ BWH.sigma k n ∈ BWH.H q t) ∧
        (out.map answer = Part.some true ↔ Binary.Factor.Perfect q t) := by
  obtain ⟨Q,fi,ii,M,h⟩ := decide Wire.computable_code
  refine ⟨Q,fi,ii,M,fun a => (h a).2,?_⟩
  intro k m n q t p hp
  dsimp only
  have e := (main_results.{u}.2.2.2.2.2.2 q t p hp).1
  have g := BWH.decision q t
  have j := g.trans (BWH.criterion.{u} q t p hp).2.2.2.1
  rw [(h _).2,(h _).1,← e,← j,← not_not (a := BWH.sigma k n ∈ BWH.H q t),← g]
  cases Wire.decideCode (Wire.encodeGame q t) <;>
    simp [bit,Part.eq_some_iff,Part.mem_some_iff,different,Ne.symm different]

theorem cyclic :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine Symbol Q),
      (∀ a, (TM0.eval M (word a)).map answer = Part.some (Cyclic.Code.decideCode a)) ∧
      ∀ {k m n r} [NeZero r], 2 ≤ r → ∀ (q : Table k m n) (t : Cyclic.Targets m r)
        (p : Fin m → ℝ), Law p →
        let out := TM0.eval M (word (Cyclic.Code.encodeGame q t))
        (out.map answer = Part.some true ↔ Cyclic.POVM.commutingValue.{u} q t p = 1) ∧
        (out.map answer = Part.some true ↔ Cyclic.Bounded q t) := by
  obtain ⟨Q,fi,ii,M,h⟩ := decide Cyclic.Code.code_primrec.to_comp
  refine ⟨Q,fi,ii,M,fun a => (h a).2,?_⟩
  intro k m n r _ hr q t p hp
  obtain ⟨_,_,_,_,_,_,s⟩ := Cyclic.main.{u}
  obtain ⟨_,a,b,c,_⟩ := s hr q t p hp
  dsimp only
  rw [(h _).2,Part.eq_some_iff,Part.mem_some_iff,eq_comm]
  exact ⟨a,(a.trans b).trans c⟩

theorem supported : Decides Support.decideCode := decide Support.computable_code
theorem membership : Decides BWH.memberCode := decide BWH.member_primrec.to_comp

/-- Certificate generation can also be performed on the same classical
machine model. Interpretation of its output is in CycSearchReport. -/
theorem witnesses : TapeFunction (fun a => Encodable.encode (Cyclic.Code.reportCode a)) :=
  simulate (Computable.encode.comp Cyclic.Code.computable_reportCode)

#print axioms binary
#print axioms cyclic
#print axioms witnesses
end XG.Tape
