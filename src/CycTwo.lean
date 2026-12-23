import CycTwoFactor
import CycTwoFinite
import CycTwoTables
import CycTwoUnitary
import CycTwoGap

/-! Modulus two and the binary models. The correspondence on tensor
factors preserves each local dimension and the given state, including
the entire table of probabilities prior to any choice of game. -/
namespace XG.Cyclic.Two
noncomputable section

variable {k m n : ℕ} {d : Fin k → ℕ}

theorem strategy_toPVM (S : Binary.Factor.Strategy k n d) :
    (strategy n d S).toPVM = pvm S.toPVM := by
  refine PVM.ext rfl ?_
  rfl

theorem factor_table (d : Fin k → ℕ) (ξ : Binary.Factor.Hilbert d) (f : CyclicProb k n) :
    (∃ S : Factor.Strategy k n 2 d, S.ξ = ξ ∧
      ∀ {m : ℕ} (q : Table k m n) e a, S.probability q e a = f (fun i => q i e) a) ↔
    (∃ S : Binary.Factor.Strategy k n d, S.ξ = ξ ∧
      ∀ {m : ℕ} (q : Table k m n) e a,
        S.probability q e a = relabel k n f (fun i => q i e) a) := by
  constructor
  · rintro ⟨S,hξ,he⟩
    obtain ⟨M,rfl⟩ := (strategy n d).surjective S
    refine ⟨M,hξ,?_⟩
    intro m q e a
    exact (strategy_probability q M e a).symm.trans (he q e (answers k a))
  · rintro ⟨M,hξ,he⟩
    refine ⟨strategy n d M,hξ,?_⟩
    intro m q e a
    obtain ⟨b,rfl⟩ := (answers k).surjective a
    exact (strategy_probability q M e b).trans (he q e b)

theorem factor_at_dim (q : Table k m n) (t : XG.Targets m) (D : ℕ) :
    AtDim q t D ↔ 0 < D ∧ ∃ M : Binary.Factor.Strategy k n (fun _ => D),
      ∀ e, M.clause q t e = 1 := by
  rw [Factor.atDim]
  constructor
  · rintro ⟨hd,S,hS⟩
    obtain ⟨M,rfl⟩ := (strategy n (fun _ => D)).surjective S
    exact ⟨hd,M,fun e => (strategy_clause q t M e).symm.trans (hS e)⟩
  · rintro ⟨hd,M,hM⟩
    exact ⟨hd,strategy n (fun _ => D) M,fun e => (strategy_clause q t M e).trans (hM e)⟩

#print axioms strategy_toPVM
#print axioms factor_table
#print axioms factor_at_dim
end
end XG.Cyclic.Two
