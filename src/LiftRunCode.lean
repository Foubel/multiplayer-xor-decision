import LiftRunSolve

/-! A uniform natural-number interface. Successful inputs decode to an
actual typed table, a target depth and a word, with no row padding. -/
namespace XG.LiftRun
open Wire (Word erase)

theorem pack_table (a : Raw) (h : OK a) :
    pack (Wire.table (data a) h.2.1) (target a) (typed a h.2.2) = a := by
  have hq : a.2.2.2.2.1.length = a.1 := h.2.1.1
  have hrow : ∀ l ∈ a.2.2.2.2.1, l.length = a.2.1 := h.2.1.2.2.1
  unfold pack
  rw [erase_typed]
  refine congrArg (fun z => (a.1,a.2.1,a.2.2.1,target a,z,source a)) ?_
  apply List.ext_getElem (List.length_ofFn.trans hq.symm)
  intro i hi hi'
  rw [List.getElem_ofFn]
  apply List.ext_getElem (List.length_ofFn.trans (hrow _ (List.getElem_mem hi')).symm)
  intro e he he'
  rw [List.getElem_ofFn]
  change (a.2.2.2.2.1.getD i []).getD e 0 = _
  simp [List.getD_eq_getElem?_getD,hi',he']

section
variable {α β : Type} [Primcodable α] [Primcodable β]

def canonical (x : ℕ) : Option α :=
  (Encodable.decode (α := α) x).bind fun a =>
    if Encodable.encode a = x then some a else none

theorem primrec_canonical : Primrec (canonical (α := α)) := by
  apply Primrec.option_bind (g := fun x (a : α) =>
    if Encodable.encode a = x then some a else none) Primrec.decode
  exact (Primrec.ite (Primrec.eq.comp (Primrec.encode.comp .snd) .fst)
    (Primrec.option_some.comp .snd) (.const none)).to₂

theorem canonical_iff (x : ℕ) (a : α) : canonical x = some a ↔ Encodable.encode a = x := by
  constructor
  · intro hx
    unfold canonical at hx
    obtain ⟨b,_,h⟩ := Option.bind_eq_some_iff.mp hx
    split at h
    · rwa [← Option.some.inj h]
    · contradiction
  · rintro rfl
    simp [canonical,Encodable.encodek]

def viaCode (f : α → Option β) (x : ℕ) : Option β := Option.casesOn (canonical x) none f

theorem viaCode_computable {f : α → Option β} (hf : Computable f) : Computable (viaCode f) :=
  Computable.option_casesOn (o := canonical) (g := fun (_ : ℕ) a => f a)
    primrec_canonical.to_comp (.const none) (hf.comp .snd).to₂

end

def solveCode := viaCode solve

theorem computable_solveCode : Computable solveCode := viaCode_computable computable_solve

theorem solveCode_eq (a : Raw) : solveCode (Encodable.encode a) = solve a := by
  rw [solveCode,viaCode,(canonical_iff _ a).mpr rfl]

theorem solveCode_pack {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m) :
    solveCode (Encodable.encode (pack q t w)) =
      (checked q t w).map (fun v => v.map erase) := by
  rw [solveCode_eq,checked_erase]

theorem solveCode_isSome (x : ℕ) :
    (solveCode x).isSome = true ↔ ∃ (k m n : ℕ) (q : Table k m n) (t : ℕ) (w : Letters m),
      Encodable.encode (pack q t w) = x ∧ 2 ≤ t ∧
        deepWord q (Grid.bound k t) (FreeGroup.mk w) := by
  constructor
  · intro hx
    unfold solveCode viaCode at hx
    cases he : canonical (α := Raw) x with
    | none => rw [he] at hx; contradiction
    | some a =>
      rw [he] at hx
      have hp := (solve_isSome a).mp hx
      refine ⟨_,_,_,Wire.table (data a) hp.1.2.1,target a,typed a hp.1.2.2,
        ?_,hp.1.1,(promise_iff a hp.1 _ (erase_typed a hp.1.2.2)).mp hp⟩
      rw [pack_table a hp.1]
      exact (canonical_iff x a).mp he
  · rintro ⟨k,m,n,q,t,w,rfl,ht,hw⟩
    rw [solveCode_eq,solve_isSome,promise_pack q t w ht]
    exact hw

#print axioms computable_solveCode
#print axioms solveCode_isSome
end XG.LiftRun
