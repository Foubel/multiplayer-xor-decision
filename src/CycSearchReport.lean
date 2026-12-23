import CycSearchCode
import CycSearchNegative
import CycSearchFormat

/-! Uniform decision, model extraction and shortest negative certificate.
No operation on the dimension bound occurs at run time. -/
namespace XG.Cyclic.Code
open Wire (Word)

/-- One search for both outputs. A pair of missing certificates denotes
a malformed input. -/
def report (r : Raw) : Option Model × Option Word :=
  if h : OK r then
    let d := Check.first r h
    match Check.reject r d with
    | some l => (none,some l)
    | none => (Visit.atSize r d,none)
  else (none,none)

theorem report_eq (r : Raw) : report r = (extract r,refutation r) := by
  by_cases h : OK r
  · simp only [report,extract,refutation,dite_eq_left h]
    cases Check.reject r (Check.first r h) <;> rfl
  · simp [report,extract,refutation,h]

theorem computable_report : Computable report :=
  (primrec_extract.to_comp.pair computable_refutation).of_eq (fun r => (report_eq r).symm)

theorem report_spec (r : Raw) :
    (¬OK r ∧ report r = (none,none)) ∨
    (OK r ∧ decideRaw r = true ∧ ∃ w, report r = (some w,none) ∧ Positive r w) ∨
    (OK r ∧ decideRaw r = false ∧ ∃ l, report r = (none,some l) ∧ Negative r l ∧
      ∀ v, Negative r v → l.length ≤ v.length) := by
  by_cases h : OK r
  · rw [report_eq]
    cases hd : decideRaw r with
    | true =>
      have hw : (extract r).isSome = true := (extract_isSome r).trans hd
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hw
      have hl : refutation r = none := by
        cases hl : refutation r with
        | none => rfl
        | some l =>
          have hg := ((refutation_iff r).mp (Option.isSome_iff_exists.mpr ⟨l,hl⟩)).2
          simp [hd] at hg
      exact .inr (.inl ⟨h,rfl,w,by rw [hw,hl],(extract_sound hw).2.2⟩)
    | false =>
      obtain ⟨l,hl,hn,hmin⟩ := (negative_spec r).mp ⟨h,hd⟩
      have hw : extract r = none := by
        have hg := (extract_isSome r).trans hd
        simpa using hg
      exact .inr (.inr ⟨h,rfl,l,by rw [hw,hl],hn,hmin⟩)
  · exact .inl ⟨h,by simp [report,h]⟩

/-- Primitive recursive extraction from the natural code. -/
def extractCode (x : ℕ) : Option Model := (decode x).bind extract

theorem primrec_extractCode : Primrec extractCode :=
  Primrec.option_bind (g := fun (_ : ℕ) a => extract a)
    primrec_checked (primrec_extract.comp Primrec.snd).to₂

def onCode {α β : Type} [Primcodable α] (f : α → β) (z : β) (x : ℕ) : β :=
  Option.casesOn (checked x) z f

theorem computable_onCode {α β : Type} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Computable f) (z : β) : Computable (onCode f z) :=
  Computable.option_casesOn (o := checked) (g := fun (_ : ℕ) a => f a)
    primrec_checked.to_comp (.const z) (hf.comp .snd).to₂

def reportCode : ℕ → Option Model × Option Word := onCode report (none,none)

theorem computable_reportCode : Computable reportCode :=
  computable_onCode computable_report _

theorem extractCode_isSome (x : ℕ) : (extractCode x).isSome = decideCode x := by
  unfold extractCode decideCode runCode decode
  cases checked (α := Raw) x <;> rfl

theorem reportCode_fst (x : ℕ) : (reportCode x).1 = extractCode x := by
  unfold reportCode onCode extractCode decode
  cases checked (α := Raw) x with
  | none => rfl
  | some a => exact congrArg Prod.fst (report_eq a)

variable {k m n r : ℕ} (q : Table k m n) (t : Targets m r)

theorem reportCode_eq : reportCode (encodeGame q t) = report (pack q t) := by
  rw [reportCode,onCode,encodeGame,(checked_iff _ (pack q t)).mpr rfl]

theorem extractCode_eq : extractCode (encodeGame q t) = extract (pack q t) := by
  rw [← reportCode_fst, reportCode_eq, report_eq]

theorem extract_spec (hr : 2 ≤ r) [NeZero r] :
    decideCode (encodeGame q t) = true ↔
      ∃ w, extract (pack q t) = some w ∧ Positive (pack q t) w ∧
        w.1 ≤ dim k m r ∧ Witness q t w.1 ∧ (∀ d, Witness q t d → w.1 ≤ d) ∧
        AtDim q t w.1 := by
  rw [code_eq, decideRaw,Option.isSome_iff_exists]
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨_,hb,hp⟩ := extract_sound hw
    have h := pack_ok q t hr
    have hm := of_positive _ h _ hp
    have hmin := fun d => extract_minimal hw h (d := d)
    rw [table_pack,target_pack] at hm hmin
    exact ⟨w,hw,hp,hb,hm,hmin,witness_tensor q t hm⟩
  · rintro ⟨w,hw,_⟩
    exact ⟨w,hw⟩

theorem refutation_spec (hr : 2 ≤ r) :
    ¬Valid q t ↔ ∃ l, refutation (pack q t) = some l ∧ Negative (pack q t) l ∧
      ∀ v, Negative (pack q t) v → l.length ≤ v.length := by
  rw [← negative_spec,and_iff_right (pack_ok q t hr),Bool.eq_false_iff,
    ← code_eq,ne_eq,code_valid q t hr]

/-- Written out in the typed free group, including minimal length among
all signed lists of clauses with the specified property. -/
theorem signed_spec (hr : 2 ≤ r) :
    ¬Valid q t ↔ ∃ u : List (Fin m × Bool),
      refutation (pack q t) = some (u.map Wire.erase) ∧
      exactWord q (FreeGroup.mk u) ∧ score t (FreeGroup.mk u) ≠ 1 ∧
      ∀ v : List (Fin m × Bool), exactWord q (FreeGroup.mk v) →
        score t (FreeGroup.mk v) ≠ 1 → u.length ≤ v.length := by
  let : NeZero r := ⟨by omega⟩
  have he (u : List (Fin m × Bool)) :
      Negative (pack q t) (u.map Wire.erase) ↔
      exactWord q (FreeGroup.mk u) ∧ score t (FreeGroup.mk u) ≠ 1 := by
    have h := negative_iff _ (pack_ok q t hr) u
    rw [table_pack,target_pack] at h
    exact h
  constructor
  · intro hn
    obtain ⟨l,hl,hN,hmin⟩ := (refutation_spec q t hr).mp hn
    obtain ⟨u,rfl⟩ := Wire.lift_list l hN.1
    obtain ⟨hw,hs⟩ := (he u).mp hN
    refine ⟨u,hl,hw,hs,?_⟩
    intro v hv hvs
    have hl := hmin _ ((he v).mpr ⟨hv,hvs⟩)
    rw [List.length_map,List.length_map] at hl
    exact hl
  · rintro ⟨u,_,hw,hs,_⟩ hv
    exact hs (hv _ hw)

#print axioms primrec_extract
#print axioms primrec_extractCode
#print axioms computable_reportCode
#print axioms report_spec
#print axioms extract_spec
#print axioms signed_spec

end XG.Cyclic.Code
