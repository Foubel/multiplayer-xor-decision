import LiftRunCode
import LiftRunScope

/-! Uniform effective lifting. On promised inputs the executable
function `run` needs no numerical threshold. The total interfaces
`checked`, `solve` and `solveCode` additionally check the promise. -/
namespace XG.LiftRun
open Wire (erase)

/-- The returned signed word is reduced and shortest among all lifts.
The typed, partial and coded executions return that same word. -/
theorem lifting {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)
    (ht : 2 ≤ t) (hw : deepWord q (Grid.bound k t) (FreeGroup.mk w)) :
    let v := run q t w ht hw
    deep t (FreeGroup.mk v) ∧
    (∀ i, FreeGroup.map (q i) (FreeGroup.mk v) = FreeGroup.map (q i) (FreeGroup.mk w)) ∧
    FreeGroup.reduce v = v ∧
    (∀ u : Letters m, deep t (FreeGroup.mk u) →
      (∀ i, FreeGroup.map (q i) (FreeGroup.mk u) = FreeGroup.map (q i) (FreeGroup.mk w)) →
      v.length ≤ u.length) ∧
    checked q t w = some v ∧
    search (pack q t w) = Part.some (v.map erase) ∧
    solveCode (Encodable.encode (pack q t w)) = some (v.map erase) := by
  obtain ⟨⟨hd,he⟩,hm⟩ := run_spec q t w ht hw
  refine ⟨hd,he,run_reduced q t w ht hw,fun u hu eq => hm u ⟨hu,eq⟩,?_,
    search_run q t w ht hw,?_⟩
  · rw [checked,dite_eq_left ht,dite_eq_left ((test_spec q t w ht).mpr hw)]
  · rw [solveCode_eq,solve_run q t w ht hw]

/-- Every part of the unbounded search apart from the minimization is
primitive recursive. The checked extraction is total computable. -/
theorem effective :
    Primrec₂ depth ∧ Primrec₂ stage ∧ Primrec test ∧ Partrec search ∧
    Computable solve ∧ Computable solveCode ∧
    ∀ {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m), 2 ≤ t →
      (deepWord q (Grid.bound k t) (FreeGroup.mk w) ↔
        ∃ v, solveCode (Encodable.encode (pack q t w)) = some (v.map (@erase m)) ∧
          Solves q t w v ∧ FreeGroup.reduce v = v ∧
          ∀ u, Solves q t w u → v.length ≤ u.length) := by
  refine ⟨primrec_depth,primrec_stage,primrec_test,partrec_search,computable_solve,
    computable_solveCode,?_⟩
  intro k m n q t w ht
  rw [← promise_pack q t w ht]
  constructor
  · intro hp
    have hw := (promise_pack q t w ht).mp hp
    obtain ⟨hs,hm⟩ := run_spec q t w ht hw
    exact ⟨run q t w ht hw,(solveCode_eq _).trans (solve_run q t w ht hw),
      hs,run_reduced q t w ht hw,hm⟩
  · rintro ⟨v,hv,_⟩
    rw [solveCode_eq] at hv
    exact (solve_sound _ hv).1

#print axioms lifting
#print axioms effective
end XG.LiftRun
