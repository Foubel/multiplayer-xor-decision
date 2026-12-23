import ObsFinite
import ObsBridge
import FinalControl

/-! A direct formulation in the observable conventions of Bene Watts
and Helton (arXiv:2010.16290v2, equations (2.3)-(2.8)). The machine is
quantified before its input. The first conjunct about the machine
specifies the language on every bit string. The second uses every
nonempty clause table without any connectivity promise. -/
namespace XG.Ref
open Turing
universe u

theorem decision {k m n : ℕ} (q : Fin k → Fin m → Fin n) (t : Fin m → ZMod 2)
    (hm : 0 < m) :
    (BWH.sigma k n ∉ BWH.H q t ↔ sSup (scores.{u} q t) = 1) ∧
    (sSup (scores.{u} q t) = 1 ↔ perfect.{u} q t) ∧
    (perfect.{u} q t ↔ tensor q t) := by
  obtain ⟨a,b⟩ := threshold.{u} q t hm
  obtain ⟨_,_,_,c,_⟩ := BWH.criterion.{u} q t _ (uniform_law hm)
  exact ⟨c.trans (a.trans b).symm, a, b.trans (tensor_iff q t).symm⟩

theorem answer :
    Primrec Wire.decideCode ∧
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine XG.Tape.Symbol Q),
      (∀ s : List Bool, ∃ d, TM0.Reaches M (TM0.init (XG.Tape.input s)) d ∧
        TM0.step M d = none ∧
        (XG.Tape.answer d.Tape.right₀ = true ↔ ∃ k, ∃ g : RatPoly.Parse.Game k,
          s = Stream.preface k g.wire ∧ perfect.{u} g.q g.t)) ∧
      ∀ {k m n : ℕ} (q : Fin k → Fin m → Fin n) (t : Fin m → ZMod 2) (hm : 0 < m),
        ∃ d, TM0.Reaches M (TM0.init (XG.Tape.input
          (Stream.preface k (RatPoly.Compile.canonical q t hm).wire))) d ∧
          TM0.step M d = none ∧
          XG.Tape.answer d.Tape.right₀ = Wire.decideCode (Wire.encodeGame q t) ∧
          (XG.Tape.answer d.Tape.right₀ = true ↔ BWH.sigma k n ∉ BWH.H q t) ∧
          (XG.Tape.answer d.Tape.right₀ = true ↔ sSup (scores.{u} q t) = 1) ∧
          (XG.Tape.answer d.Tape.right₀ = true ↔ perfect.{u} q t) ∧
          (XG.Tape.answer d.Tape.right₀ = true ↔ tensor q t) := by
  obtain ⟨Q,fi,ii,M,H,G⟩ := FinalControl.all_games.{0,0,0}
  refine ⟨Size.code_primrec,Q,fi,ii,M,?_,?_⟩
  · intro s
    obtain ⟨d,r,h,a⟩ := H s
    refine ⟨d,r,h,?_⟩
    rw [a]
    exact exists_congr fun k => exists_congr fun g =>
      and_congr_right fun _ => (threshold.{u} g.q g.t g.hm).2.symm
  intro k m n q t hm
  obtain ⟨d,r,h,b,a,_⟩ := G q t hm
  obtain ⟨c,e,f⟩ := decision.{u} q t hm
  exact ⟨d,r,h,b,a,a.trans c,(a.trans c).trans e,((a.trans c).trans e).trans f⟩

#print axioms decision
#print axioms answer
end XG.Ref
