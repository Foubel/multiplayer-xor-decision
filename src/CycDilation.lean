import CycRow
import CycSquare
import CycBlock
import CycPvmUniverse

/-! Naimark dilation with one independent register per player-question
pair. After each step the enlarged operators still commute between players.
The construction preserves all joint probabilities before the game is chosen. -/
namespace XG.Cyclic.POVM
noncomputable section
universe u v
variable {k m n r : ℕ} [NeZero r]
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (M : POVM k n r V)

theorem partial_dilation (s : Finset (Fin k × Fin n)) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (N : POVM k n r W),
      N.probability = M.probability ∧ ∀ c ∈ s, Projections (N.P c.1 c.2) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨V,inferInstance,inferInstance,inferInstance,M,rfl,by simp⟩
  | @insert c s _ ih =>
    obtain ⟨W,_,_,_,N,hN,hproj⟩ := ih
    obtain ⟨S,hs,hu,he,hc⟩ :=
      root_family _ (N.adj c.1 c.2) (N.pos _ _) (N.total _ _)
    obtain ⟨T,_,_,_,⟨E⟩⟩ := block.{u} S hs hu
    refine ⟨T,inferInstance,inferInstance,inferInstance,E.promote N c hc,
      (E.probability N c hc he).trans hN,?_⟩
    intro b hb
    exact E.lifted_pvm N c b.1 b.2 ((Finset.mem_insert.mp hb).imp_right (hproj b))

theorem dilation :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (N : PVM k n r W), N.effects.probability = M.probability := by
  obtain ⟨W,_,_,_,N,hN,hproj⟩ := M.partial_dilation Finset.univ
  let Q : PVM k n r W :=
    ⟨N.ξ,N.unit,N.P,fun i x => hproj (i,x) (Finset.mem_univ _),N.cross⟩
  exact ⟨W,inferInstance,inferInstance,inferInstance,Q,hN⟩

theorem probability_nonneg (x : Fin k → Fin n) (a : Fin k → ZMod r) :
    0 ≤ M.probability x a := by
  obtain ⟨_,_,_,_,N,hN⟩ := M.dilation
  rw [← hN,N.effects_probability (m := 1) (fun i _ => x i) 0]
  exact N.probability_nonneg _ _ _

theorem probability_total (x : Fin k → Fin n) :
    ∑ a, M.probability x a = 1 := by
  obtain ⟨_,_,_,_,N,hN⟩ := M.dilation
  rw [← hN]
  simp only [N.effects_probability (m := 1) (fun i _ => x i) 0]
  exact N.probability_total _ _

variable (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

theorem outcomes_eq :
    outcomes.{u} q t p = Cyclic.outcomes.{u} q t p := by
  ext z
  constructor
  · rintro ⟨_,_,_,_,M,rfl⟩
    obtain ⟨W,_,_,_,N,hN⟩ := M.dilation
    exact ⟨W,inferInstance,inferInstance,inferInstance,N,
      (N.effects_win q t p).symm.trans (N.effects.win_eq M hN q t p)⟩
  · rintro ⟨W,_,_,_,N,rfl⟩
    exact ⟨W,inferInstance,inferInstance,inferInstance,N.effects,N.effects_win q t p⟩

theorem value_eq :
    commutingValue.{u} q t p = Cyclic.commutingValue.{v} q t p :=
  congrArg sSup ((outcomes_eq q t p).trans (Cyclic.outcomes_eq q t p))

#print axioms dilation
#print axioms probability_nonneg
#print axioms probability_total
#print axioms outcomes_eq
#print axioms value_eq
end
end XG.Cyclic.POVM
