import LiftTwoRun

/-! A single specification for the unbounded and total procedures. -/
namespace XG.LiftRun
open Wire (erase Word)
variable {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)

def Optimal (v : Letters m) : Prop :=
  Solves q t w v ∧ FreeGroup.reduce v = v ∧
  ∀ u, Solves q t w u → v.length ≤ u.length

def Reports (out : Option Word) : Prop :=
  (out.isSome = true ↔ ∃ v, Solves q t w v) ∧
  ∀ u, out = some u →
    ∃ v, v.map erase = u ∧ Optimal q t w v ∧ search (pack q t w) = Part.some u

theorem typed_optimal (ht : 2 ≤ t) (h : Has (pack q t w)) :
    ∃ v, v.map erase = seek (pack q t w) h ∧ Optimal q t w v := by
  obtain ⟨_,hs,hm⟩ := seek_spec (pack q t w) h
  let v : Letters m := typed (pack q t w) hs.1
  have he : v.map erase = seek (pack q t w) h := erase_typed (pack q t w) hs.1
  have hv : Solves q t w v := by rwa [← good_pack q t w ht,he]
  have hmin (u : Letters m) (hu : Solves q t w u) : v.length ≤ u.length := by
    have e := hm _ ((good_pack q t w ht u).mpr hu)
    rwa [← he,List.length_map,List.length_map] at e
  refine ⟨v,he,hv,?_,hmin⟩
  apply FreeGroup.reduce.red.sublist.eq_of_length
  refine le_antisymm FreeGroup.reduce.red.length_le (hmin _ ?_)
  rw [Solves,← FreeGroup.toWord_mk,FreeGroup.mk_toWord]
  exact hv

theorem reports_of_test (ht : 2 ≤ t) (p : Raw → Bool)
    (hp : ∀ a, p a = true → Has a)
    (he : p (pack q t w) = true ↔ ∃ v, Solves q t w v) :
    Reports q t w (Allowed.extract p hp (pack q t w)) := by
  by_cases h : p (pack q t w) = true
  · rw [Allowed.extract,dite_eq_left h]
    refine ⟨iff_of_true rfl (he.mp h),?_⟩
    rintro u e
    rw [← Option.some.inj e]
    obtain ⟨v,hv,hm⟩ := typed_optimal q t w ht (hp _ h)
    exact ⟨v,hv,hm,search_eq _ _⟩
  · rw [Allowed.extract,dite_eq_right h]
    exact ⟨iff_of_false (by decide) (mt he.mpr h),fun _ e => nomatch e⟩

theorem depth_two :
    Reports q 2 w (codeTwo (Encodable.encode (pack q 2 w))) ∧
    ((codeTwo (Encodable.encode (pack q 2 w))).isSome = true ↔
      Lat.Query.vector w ∈ lattice (exactWord q)) := by
  rw [codeTwo,viaCode,(canonical_iff _ (pack q 2 w)).mpr rfl]
  have H : Reports q 2 w (solveTwo (pack q 2 w)) :=
    reports_of_test q 2 w le_rfl acceptsTwo _ (acceptsTwo_pack q w)
  exact ⟨H,H.1.trans (two_iff q w)⟩

theorem depth_two_tape : Tape.TapeFunction (fun a => Encodable.encode (codeTwo a)) :=
  Tape.simulate (Computable.encode.comp codeTwoC)

theorem reports_unique {a b : Option Word} (ha : Reports q t w a) (hb : Reports q t w b) :
    a = b := by
  have e := ha.1.trans hb.1.symm
  cases a <;> cases b <;> try simp at e
  · rfl
  · rename_i u v
    obtain ⟨_,_,_,hu⟩ := ha.2 u rfl
    obtain ⟨_,_,_,hv⟩ := hb.2 v rfl
    exact congrArg some (Part.some_inj.mp (hu.symm.trans hv))

#print axioms depth_two
#print axioms depth_two_tape
end XG.LiftRun
