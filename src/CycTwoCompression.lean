import CycDilation

/-! The register construction also supplies an isometry, simultaneous
compression on every list of distinct players, and the exact size of the
constructed space for finite-dimensional input. This step works before
specializing the cyclic alphabet to two outcomes. -/
namespace XG.Cyclic.POVM
noncomputable section
universe u

variable {k n r : ℕ} [NeZero r]
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem register_dimension (r : ℕ) [NeZero r] (W : Type u)
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] :
    Module.finrank ℂ (Block.Space (ZMod r) W) = (r+1) * Module.finrank ℂ W := by
  rw [(PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option (ZMod r) => W)).toLinearEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  simp [ZMod.card]

variable [CompleteSpace V] (M : POVM k n r V)

private theorem partial_compression (s : Finset (Fin k × Fin n)) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (N : POVM k n r W) (J : V →ₗᵢ[ℂ] W),
      J M.ξ = N.ξ ∧
      (∀ (l : List (Fin k)), l.Nodup → ∀ (x : Fin k → Fin n) (a : Fin k → ZMod r) (z y : V),
        inner ℂ (J z) ((l.map fun i => N.P i (x i) (a i)).prod (J y)) =
        inner ℂ z ((l.map fun i => M.P i (x i) (a i)).prod y)) ∧
      (FiniteDimensional ℂ V → FiniteDimensional ℂ W ∧
        Module.finrank ℂ W = (r + 1)^s.card * Module.finrank ℂ V) ∧
      ∀ c ∈ s, Projections (N.P c.1 c.2) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨V,inferInstance,inferInstance,inferInstance,M,LinearIsometry.id,rfl,
      fun _ _ _ _ _ _ => rfl,fun hv => ⟨hv,by simp⟩,by simp⟩
  | @insert c s h ih =>
    obtain ⟨W,_,_,_,N,J,hξ,hjoint,hfin,hproj⟩ := ih
    obtain ⟨S,hs,hu,he,hc⟩ := root_family _ (N.adj c.1 c.2) (N.pos _ _) (N.total _ _)
    let E := Block.dilation S hs hu
    refine ⟨Block.Space (ZMod r) W,inferInstance,inferInstance,inferInstance,
      E.promote N c hc,E.embed.comp J,congrArg E.embed hξ,?_,?_,?_⟩
    · intro l hl x a z y
      exact (E.compression N c x a he l hl (J z) (J y)).trans (hjoint l hl x a z y)
    · intro hv
      obtain ⟨hw,hd⟩ := hfin hv
      refine ⟨inferInstance,?_⟩
      rw [register_dimension,hd,Finset.card_insert_of_notMem h,pow_succ',mul_assoc]
    · intro b hb
      exact E.lifted_pvm N c b.1 b.2 ((Finset.mem_insert.mp hb).imp_right (hproj b))

/-- One projective realization compresses all products with at most one
question per player. There is no claim for repeated measurements of a player. -/
theorem dilation_compression :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (_ : CompleteSpace W) (N : PVM k n r W) (J : V →ₗᵢ[ℂ] W),
      J M.ξ = N.ξ ∧ N.effects.probability = M.probability ∧
      (∀ (l : List (Fin k)), l.Nodup → ∀ (x : Fin k → Fin n) (a : Fin k → ZMod r) (z y : V),
        inner ℂ (J z) ((l.map fun i => N.P i (x i) (a i)).prod (J y)) =
        inner ℂ z ((l.map fun i => M.P i (x i) (a i)).prod y)) ∧
      (FiniteDimensional ℂ V → FiniteDimensional ℂ W ∧
        Module.finrank ℂ W = (r + 1)^(k*n) * Module.finrank ℂ V) := by
  obtain ⟨W,_,_,_,N,J,hξ,hjoint,hfin,hproj⟩ := M.partial_compression Finset.univ
  let Q : PVM k n r W :=
    ⟨N.ξ,N.unit,N.P,fun i x => hproj (i,x) (Finset.mem_univ _),N.cross⟩
  refine ⟨W,inferInstance,inferInstance,inferInstance,Q,J,hξ,?_,hjoint,?_⟩
  · funext x a
    change (inner ℂ N.ξ (N.project x a N.ξ)).re = _
    rw [← hξ]
    exact congrArg Complex.re (hjoint _ (List.nodup_finRange _) x a M.ξ M.ξ)
  · simpa using hfin

#print axioms dilation_compression
end
end XG.Cyclic.POVM
