import EraseResult

/-! A shortest pointed lift, with an independent finite obstruction in
the negative case. All erasures are allowed, including an empty target. -/
namespace XG.Marked
open XG.LiftRun (Letters)
open XG.Wire (Word erase)
variable {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)

theorem some_iff (ht : 2 ≤ t) :
    (solve (input q t w)).isSome = true ↔ ∃ v, Solves q t w v := by
  rw [solve,accepted,check_input q t w ht]

theorem none_iff (ht : 2 ≤ t) :
    solve (input q t w) = none ↔ ∃ b, LiftRun.Book.Test (growRaw (input q t w)) b := by
  rw [grow_input,← LiftRun.Book.alternatives (grow q) t (wrap w) ht,← exists_iff]
  exact (Option.not_isSome_iff_eq_none (o := solve (input q t w))).symm.trans
    (not_congr (some_iff q t w ht))

theorem promised (ht : 2 ≤ t)
    (hw : Pointed.deepWord q (Grid.bound k t) (FreeGroup.mk w)) :
    ∃ v : Letters m, solve (input q t w) = some (v.map erase) ∧ Optimal q t w v := by
  obtain ⟨z,hz,he⟩ := Pointed.lift_word q t ht (FreeGroup.mk w) hw
  have H : Solves q t w z.toWord := by
    rw [Solves,FreeGroup.mk_toWord]
    exact ⟨hz,he⟩
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ((some_iff q t w ht).mpr ⟨_,H⟩)
  obtain ⟨v,hv,hmin⟩ := optimal q t w ht hu
  exact ⟨v,hu.trans (congrArg some hv.symm),hmin⟩

theorem unpromised :
    Computable solveCode ∧
    Tape.TapeFunction (fun a => Encodable.encode (solveCode a)) ∧
    Tape.Decides (fun a => (solveCode a).isSome) ∧
    ∀ {k m n} (q : Table k m n) (t : ℕ) (w : Letters m), 2 ≤ t →
      let a := input q t w
      let out := solveCode (Encodable.encode a)
      (out.isSome = true ↔ ∃ v, Solves q t w v) ∧
      (out = none ↔ ∃ b, LiftRun.Book.Test (growRaw a) b) ∧
      (∀ u, out = some u → ∃ v : Letters m, v.map erase = u ∧ Optimal q t w v) ∧
      (Pointed.deepWord q (Grid.bound k t) (FreeGroup.mk w) →
        ∃ v : Letters m, out = some (v.map erase) ∧ Optimal q t w v) := by
  refine ⟨computable_code,Tape.simulate (Computable.encode.comp computable_code),
    Tape.decide (Primrec.option_isSome.to_comp.comp computable_code),?_⟩
  intro k m n q t w ht
  dsimp only
  rw [code_eq]
  exact ⟨some_iff q t w ht,none_iff q t w ht,fun _ h => optimal q t w ht h,
    promised q t w ht⟩

#print axioms unpromised
#print axioms code_domain
end XG.Marked
