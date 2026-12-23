import CycSearchCore

/-! A single natural-number decision function for all input sizes
and all moduli at least two. The decoder checks canonicity, including
the exact representation of every residue. -/
namespace XG.Cyclic.Code

/-- All successful raw decodings are exact, with no row padding. -/
theorem pack_table (a : Raw) (h : OK a) : pack (table a h) (target a) = a := by
  have ht : (entries a).length = a.2.1 := by
    simpa only [base, List.length_map] using h.2.1.2.1
  have hq : a.2.2.2.2.1.length = a.1 := h.2.1.1
  have hq' : ∀ l ∈ a.2.2.2.2.1, l.length = a.2.1 := h.2.1.2.2.1
  refine congrArg (fun z => (a.1,a.2.1,a.2.2.1,modulus a,z))
    (congrArg₂ Prod.mk ?_ ?_)
  · apply List.ext_getElem (List.length_ofFn.trans hq.symm)
    intro i hi hi'
    rw [List.getElem_ofFn]
    apply List.ext_getElem (List.length_ofFn.trans (hq' _ (List.getElem_mem hi')).symm)
    intro e he he'
    rw [List.getElem_ofFn]
    change (a.2.2.2.2.1.getD i []).getD e 0 = _
    simp [List.getD_eq_getElem?_getD,hi',he']
  · apply List.ext_getElem (List.length_ofFn.trans ht.symm)
    intro e he he'
    rw [List.getElem_ofFn,target_val a h]
    change (entries a).getD e 0 = (entries a)[e]
    simp [List.getD_eq_getElem?_getD,he']

section Canonical
variable {α : Type} [Primcodable α]

def checked (x : ℕ) : Option α :=
  (Encodable.decode (α := α) x).bind fun a =>
    if Encodable.encode a = x then some a else none

theorem primrec_checked : Primrec (checked (α := α)) := by
  apply Primrec.option_bind (g := fun x (a : α) =>
    if Encodable.encode a = x then some a else none) Primrec.decode
  exact (Primrec.ite (Primrec.eq.comp (Primrec.encode.comp .snd) .fst)
    (Primrec.option_some.comp .snd) (.const none)).to₂

theorem checked_iff (x : ℕ) (a : α) : checked x = some a ↔ Encodable.encode a = x := by
  constructor
  · intro hx
    unfold checked at hx
    obtain ⟨b,_,h⟩ := Option.bind_eq_some_iff.mp hx
    by_cases he : Encodable.encode b = x
    · rw [ite_eq_left he] at h
      rw [← Option.some.inj h,he]
    · rw [ite_eq_right he] at h
      contradiction
  · rintro rfl
    simp [checked, Encodable.encodek]

def runCode (f : α → Bool) (x : ℕ) : Bool := Option.casesOn (checked x) false f

theorem primrec_runCode {f : α → Bool} (hf : Primrec f) : Primrec (runCode f) :=
  Primrec.option_casesOn (o := checked) (g := fun (_ : ℕ) (a : α) => f a)
    primrec_checked (.const false) (hf.comp Primrec.snd).to₂

end Canonical

abbrev decode := checked (α := Raw)

def decideCode : ℕ → Bool := runCode decideRaw

theorem code_primrec : Primrec decideCode := primrec_runCode raw_primrec

variable {k m n r : ℕ} (q : Table k m n) (t : Targets m r)

theorem code_eq : decideCode (encodeGame q t) = decideRaw (pack q t) := by
  rw [decideCode,runCode,encodeGame,(checked_iff _ (pack q t)).mpr rfl]

theorem code_valid (hr : 2 ≤ r) : decideCode (encodeGame q t) = true ↔ Valid q t := by
  let : NeZero r := ⟨by omega⟩
  rw [code_eq,raw_valid _ (pack_ok q t hr),table_pack,target_pack]
  rfl

theorem code_decision (hr : 2 ≤ r) [NeZero r] :
    decideCode (encodeGame q t) = decision q t :=
  Bool.eq_iff_iff.mpr ((code_valid q t hr).trans (decision_spec q t).symm)

theorem code_spec (x : ℕ) :
    decideCode x = true ↔ ∃ k m n r, ∃ q : Table k m n, ∃ t : Targets m r,
      2 ≤ r ∧ encodeGame q t = x ∧ Valid q t := by
  constructor
  · intro hx
    rw [decideCode,runCode] at hx
    cases he : checked (α := Raw) x with
    | none => rw [he] at hx; contradiction
    | some a =>
      rw [he] at hx
      obtain ⟨ha,hv⟩ := (raw_spec a).mp hx
      refine ⟨_,_,_,_,table a ha,target a,ha.1,?_,hv⟩
      rw [encodeGame,pack_table]
      exact (checked_iff x a).mp he
  · rintro ⟨_,_,_,_,q,t,hr,rfl,hv⟩
    exact (code_valid q t hr).mpr hv

#print axioms code_primrec
#print axioms code_valid
#print axioms code_spec

end XG.Cyclic.Code
