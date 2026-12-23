import TapeAudit

/-! Cross-check the state models, the order of quantifiers for the
uniform machine, and a strict obstruction before choosing a law. -/
namespace XG.FinalControl
open XG Turing
universe u v w

theorem dictionary {k n : ℕ} (f : Cyclic.Two.CyclicProb k n) :
    (∃ (A : Type w) (_ : CStarAlgebra A) (_ : PartialOrder A) (_ : StarOrderedRing A)
        (M : Cyclic.Algebraic.Model k n 2 A), M.probability = f) ↔
      ∃ (V : Type u) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
        (_ : CompleteSpace V) (M : Binary.Large.Model k n V),
        M.Positive ∧ M.effectProb = Cyclic.Two.relabel k n f :=
  (Cyclic.Algebraic.tables.{w} f).trans (Cyclic.Two.effect_table.{w,u} f)

#print axioms dictionary

theorem all_games :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Inhabited Q) (M : TM0.Machine XG.Tape.Symbol Q),
      (∀ s, ∃ d, TM0.Reaches M (TM0.init (XG.Tape.input s)) d ∧
        TM0.step M d = none ∧
        (XG.Tape.answer d.Tape.right₀ = true ↔ ∃ k, ∃ g : RatPoly.Parse.Game k,
          s = Stream.preface k g.wire ∧ Binary.Factor.Perfect g.q g.t)) ∧
      ∀ {k m n} (q : Table k m n) (t : Targets m) (hm : 0 < m),
        ∃ d, TM0.Reaches M (TM0.init (XG.Tape.input
          (Stream.preface k (RatPoly.Compile.canonical q t hm).wire))) d ∧
          TM0.step M d = none ∧
          XG.Tape.answer d.Tape.right₀ = Wire.decideCode (Wire.encodeGame q t) ∧
          (XG.Tape.answer d.Tape.right₀ = true ↔ BWH.sigma k n ∉ BWH.H q t) ∧
          (XG.Tape.answer d.Tape.right₀ = true ↔ Binary.Large.Effect.commutingValue.{u}
            q t (fun _ => (m : ℝ)⁻¹) = 1) ∧
          ∀ p : Fin m → ℝ, Law p →
            (XG.Tape.answer d.Tape.right₀ = true ↔ 1 ∈ Binary.Large.Effect.outcomes.{u} q t p) ∧
            (XG.Tape.answer d.Tape.right₀ = true ↔ Binary.Large.commutingValue.{v} q t p = 1) ∧
            (XG.Tape.answer d.Tape.right₀ = true ↔ Cyclic.Algebraic.value.{w} q t p = 1) ∧
            (XG.Tape.answer d.Tape.right₀ = true ↔ 1 ∈ Cyclic.Algebraic.outcomes.{w} q t p) ∧
            (XG.Tape.answer d.Tape.right₀ = true ↔ Binary.Factor.Perfect q t) := by
  obtain ⟨Q,fi,ii,M,H,G⟩ := XG.Tape.Audit.binary_game.{0}
  refine ⟨Q,fi,ii,M,?_,?_⟩
  · intro s
    obtain ⟨d,r,h,_,a⟩ := H s
    exact ⟨d,r,h,by rw [a,Stream.xor_spec]⟩
  intro k m n q t hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hu : Law (fun _ : Fin m => (m : ℝ)⁻¹) :=
    ⟨fun _ => inv_pos.mpr hm',by simp [hm'.ne']⟩
  obtain ⟨d,r,h,_,a⟩ := G k (RatPoly.Compile.canonical q t hm) _ hu
  refine ⟨d,r,h,Bool.eq_iff_iff.mpr (a.trans (BWH.decision q t).symm),
    a,a.trans (BWH.criterion.{u} q t _ hu).2.1,?_⟩
  intro p hp
  obtain ⟨_,_,b,f,_⟩ := BWH.criterion.{u} q t p hp
  have c := a.trans (Cyclic.Algebraic.sigma.{w} q p t hp).symm
  exact ⟨a.trans b,a.trans (BWH.criterion.{v} q t p hp).1,c,
    c.trans (Cyclic.Algebraic.criterion.{w} q t p (by decide) hp).2.2,a.trans f⟩

#print axioms all_games

theorem obstruction {k m n : ℕ} (q : Table k m n) (t : Targets m)
    (hx : BWH.sigma k n ∈ BWH.H q t) :
    ∃ l : List (Fin m), BWH.word q t l = BWH.sigma k n ∧ 0 < l.length ∧
      ∀ p : Fin m → ℝ, Law p →
        ∃ μ : ℝ, 0 < μ ∧ (∀ i, μ ≤ p i) ∧
          Cyclic.Algebraic.value.{w} q t p ≤ 1 - μ / (l.length : ℝ)^2 ∧
          1 - μ / (l.length : ℝ)^2 < 1 := by
  obtain ⟨l,hl⟩ := (BWH.mem_iff q t _).mp hx
  have hd : 0 < l.length := by
    cases l with
    | nil => exact False.elim (BWH.sigma_ne_one k n hl.symm)
    | cons => simp
  refine ⟨l,hl,hd,?_⟩
  intro p hp
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (RatPoly.Compile.law_pos hp)
  obtain ⟨e,_,he⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  have hm : ∀ i, p e ≤ p i := fun i => he i (Finset.mem_univ _)
  have he' := hp.1 e
  refine ⟨p e,he',hm,?_,sub_lt_self _ (by positivity)⟩
  rw [Cyclic.Algebraic.value_eq.{w,0},Cyclic.Two.positive_value.{0,0}]
  exact (BWH.gap_sharp.{0} q t hl p hp hm).2.2

#print axioms obstruction
end XG.FinalControl
