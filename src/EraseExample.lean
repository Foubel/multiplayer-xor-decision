import EraseCertificate

/-! The section at the origin preserves solution existence but can
destroy optimality. A two-row counterexample with three columns. -/
namespace XG.Marked
open XG.LiftRun (Letters)
variable {k m n : ℕ}

def view (q : Table k m n) (i : Fin k) (v : Letters m) : Letters n :=
  v.filterMap fun x => (q i x.1).map (fun b => (b,x.2))

theorem view_mk (q : Table k m n) (i : Fin k) (v : Letters m) :
    Pointed.read q i (FreeGroup.mk v) = FreeGroup.mk (view q i v) := by
  induction v with
  | nil => exact map_one _
  | cons p v ih =>
    obtain ⟨e,b⟩ := p
    have H : FreeGroup.mk ((e,b) :: v) =
        (if b then FreeGroup.of e else (FreeGroup.of e)⁻¹) * FreeGroup.mk v := by
      cases b <;> rfl
    rw [H,map_mul,ih]
    unfold view
    rw [List.filterMap_cons]
    cases he : q i e <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, map_inv,
      Pointed.read_of,he,Pointed.letter,inv_one,one_mul] <;> rfl

theorem min_view (q : Table k m n) (i : Fin k) {w v : Letters m} {t : ℕ}
    (h : Solves q t w v) : (FreeGroup.reduce (view q i w)).length ≤ v.length := by
  rw [←FreeGroup.toWord_mk,←view_mk,←h.2 i,view_mk,FreeGroup.toWord_mk]
  exact FreeGroup.reduce.red.length_le.trans (List.length_filterMap_le _ _)

namespace Example

def q : Table 2 3 2 := fun i e =>
  if i = 0 then if e = 0 then some 0 else if e = 1 then some 1 else none
  else if e = 2 then some 1 else some 0

def w : Letters 3 := [(0,true),(2,false),(1,true),(0,false),(2,true),(1,false)]
def z : Letters 4 := [(1,true),(3,false),(2,true),(1,false),(3,true),(2,false)]
def u : Letters 3 := [(0,true),(1,true),(0,false),(1,false)]

theorem short : Optimal q 2 w u := by
  refine ⟨⟨(LiftRun.depth_erase (by decide : 0 < 2) u).mp ?_,?_⟩,?_,?_⟩
  · decide
  · intro i
    apply FreeGroup.toWord_injective
    rw [view_mk,view_mk,FreeGroup.toWord_mk,FreeGroup.toWord_mk]
    fin_cases i <;> decide
  · decide
  · intro v hv
    exact (show u.length = (FreeGroup.reduce (view q 0 w)).length by decide).le.trans
      (min_view q 0 hv)

theorem shift : FreeGroup.mk (wrap w) = FreeGroup.mk z := by
  apply FreeGroup.toWord_injective
  rw [FreeGroup.toWord_mk,FreeGroup.toWord_mk]
  decide

theorem long : LiftRun.Optimal (grow q) 2 (wrap w) z := by
  refine ⟨⟨(LiftRun.depth_erase (by decide : 0 < 2) z).mp ?_,?_⟩,?_,?_⟩
  · decide
  · intro i
    rw [shift]
  · decide
  · intro v hv
    have H := (hv.2 0).symm
    rw [shift,FreeGroup.map.mk,FreeGroup.map.mk] at H
    have E := congrArg FreeGroup.toWord H
    rw [FreeGroup.toWord_mk,FreeGroup.toWord_mk] at E
    have T : z.length =
        (FreeGroup.reduce (z.map fun p => (grow q 0 p.1,p.2))).length := by decide
    rw [T,E]
    exact FreeGroup.reduce.red.length_le.trans (by simp)

theorem loss :
    LiftRun.Optimal (grow q) 2 (wrap w) z ∧
    (Pointed.erase (tagEquiv 3) (FreeGroup.mk z)).toWord = w ∧
    Solves q 2 w w ∧ Optimal q 2 w u ∧ u.length = 4 ∧ w.length = 6 ∧ ¬ Optimal q 2 w w := by
  have H := long
  have he : Pointed.erase (tagEquiv 3) (FreeGroup.mk z) = FreeGroup.mk w := by
    rw [←shift,mk_wrap,Pointed.erase_encode]
  refine ⟨H,?_,?_,short,rfl,rfl,fun hh => ?_⟩
  · rw [he,FreeGroup.toWord_mk]
    decide
  · rw [solves_iff,LiftRun.Solves,shift]
    exact ⟨H.1.1,fun _ => rfl⟩
  · exact (by decide : ¬ w.length ≤ u.length) (hh.2.2 _ short.1)

#print axioms loss
end Example
end XG.Marked
