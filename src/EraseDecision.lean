import EraseChoose

/-! No oracle for integer membership. An arbitrary vector may be supplied
as a signed word. The shortest exact representative depends only on the
vector up to possible ties. -/
namespace XG.Marked.Rep
open XG.LiftRun (Raw Letters canonical viaCode canonical_iff)
open XG.Lat.Query (vector represent represent_exact)
open XG.Wire (Word erase)
variable {k m n : ℕ} (q : Table k m n) (w : Letters m)

theorem succeeds : (solve (input q 2 w)).isSome = true ↔
    vector w ∈ Pointed.lattice (Pointed.exactWord q) := by
  rw [accepted,enabled,Bool.and_eq_true_iff,check_input q 2 w le_rfl,two_iff]
  exact and_iff_right (decide_eq_true rfl)

theorem succeeds_code (x : ℕ) :
    (code x).isSome = true ↔ ∃ (k m n : ℕ) (q : Table k m n) (w : Letters m),
      Encodable.encode (input q 2 w) = x ∧ vector w ∈ Pointed.lattice (Pointed.exactWord q) := by
  constructor
  · intro hx
    unfold code viaCode at hx
    cases he : canonical (α := Raw) x with
    | none => rw [he] at hx; contradiction
    | some a =>
      rw [he] at hx
      change (solve a).isSome = true at hx
      have ⟨ht,hc⟩ := Bool.and_eq_true_iff.mp ((accepted a).symm.trans hx)
      have hv : Valid a := by
        by_contra hn
        simp [check,hn] at hc
      obtain ⟨k,m,n,b,d,v,_,rfl⟩ := (valid_iff a).mp hv
      have h2 : d = 2 := of_decide_eq_true ht
      subst d
      exact ⟨_,_,_,b,v,(canonical_iff _ _).mp he,(succeeds b v).mp hx⟩
  · rintro ⟨k,m,n,b,v,rfl,h⟩
    rwa [code_eq,succeeds]

theorem minimal {u : Word} (h : solve (input q 2 w) = some u) :
    ∃ z : Letters m, z.map erase = u ∧ Pointed.exactWord q (FreeGroup.mk z) ∧
      vector z = vector w ∧ FreeGroup.reduce z = z ∧
      ∀ y : Letters m, Pointed.exactWord q (FreeGroup.mk y) → vector y = vector w →
        z.length ≤ y.length := by
  obtain ⟨hu,hh⟩ := optimum _ h
  let z : Letters m := LiftRun.typed _ hu.1
  have he : z.map erase = u := LiftRun.erase_typed _ hu.1
  obtain ⟨hz,hv⟩ := (representative_iff q w z).mp ((congrArg _ he).mpr hu)
  have H (y : Letters m) (hy : Pointed.exactWord q (FreeGroup.mk y)) (hc : vector y = vector w) :
      z.length ≤ y.length := by
    have l := hh _ ((representative_iff q w y).mpr ⟨hy,hc⟩)
    rwa [← he,List.length_map,List.length_map] at l
  refine ⟨_,he,hz,hv,?_,H⟩
  apply FreeGroup.reduce.red.sublist.eq_of_length
  refine le_antisymm FreeGroup.reduce.red.length_le (H _ ?_ ?_)
  · rwa [←FreeGroup.toWord_mk,FreeGroup.mk_toWord]
  · rw [vector,←FreeGroup.toWord_mk,FreeGroup.mk_toWord]
    exact hv

theorem network :
    Computable code ∧ Tape.TapeFunction (fun a => Encodable.encode (code a)) ∧
    Tape.Decides (fun a => (code a).isSome) ∧
    ∀ {k m n} (q : Table k m n) (x : Fin m → ℤ),
      let a := input q 2 (represent x)
      let out := code (Encodable.encode a)
      (out.isSome = true ↔ x ∈ Pointed.lattice (Pointed.exactWord q)) ∧
      (out.isSome = true ↔ x ∈ Pointed.lattice (Pointed.deepWord q (Grid.bound k 2))) ∧
      (out = none ↔ ∃ b, LiftRun.Book.Test (growRaw a) b) ∧
      ∀ u, out = some u → ∃ z : Letters m, z.map erase = u ∧
        Pointed.exactWord q (FreeGroup.mk z) ∧ vector z = x ∧ FreeGroup.reduce z = z ∧
        ∀ y : Letters m, Pointed.exactWord q (FreeGroup.mk y) → vector y = x →
          z.length ≤ y.length := by
  refine ⟨codeC,Tape.simulate (Computable.encode.comp codeC),
    Tape.decide (Primrec.option_isSome.to_comp.comp codeC),?_⟩
  intro k m n q x
  dsimp only
  rw [code_eq]
  have yes := succeeds q (represent x)
  rw [represent_exact] at yes
  refine ⟨yes,?_,?_,?_⟩
  · rwa [←Pointed.latticeEquality q]
  · rw [←none_iff q 2 (represent x) le_rfl,←Option.not_isSome_iff_eq_none,
      ←Option.not_isSome_iff_eq_none,yes,some_iff q 2 _ le_rfl,two_iff,represent_exact]
  · intro u hu
    have h := minimal q _ hu
    rwa [represent_exact] at h

#print axioms network
#print axioms succeeds_code
end XG.Marked.Rep
