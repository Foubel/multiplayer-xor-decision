import LatRacePR
import CycSearchReport
import TapeDecision

/-! A single Turing-computable procedure with disjoint certificate types.
The only unbounded minimization is on a primitive recursive stage. -/
namespace XG.Lat.Query
open Cyclic.Code Primrec
open Wire (Vec Word)

def test (a : Data) (d : ℕ) := if OK a then decide (Stop a d) else true

theorem testP : Primrec₂ test := by
  unfold Primrec₂ test
  exact Primrec.ite (okP.comp fst) (stopP.decide.comp fst snd) (const true)

theorem stage_computable : Computable stage := by
  apply (Partrec.rfind (p := fun a d => Part.some (test a d)) testP.to_comp).of_eq_tot
  intro a
  apply (Nat.mem_rfind (p := fun d => Part.some (test a d))).mpr
  by_cases h : OK a
  · constructor
    · simp [test,h,stage_spec h]
    · intro m hm
      have hn : ¬Stop a m := fun e => (Nat.not_le_of_lt hm) (stage_le h e)
      simp [test,h,hn]
  · simp [stage,h,test]

set_option maxHeartbeats 650000 in
theorem maybeP : Primrec₂ maybeAt := by
  let r : Data × ℕ → ℕ := fun a => a.2 + 2
  have hr : Primrec r := nat_add.comp snd (const 2)
  have hc : Primrec fun a : Data × ℕ =>
      (separator a.1 (r a)).map (fun v => (r a,v)) :=
    option_map (separatorP.comp fst hr) ((hr.comp fst).pair snd).to₂
  have hf : Primrec fun a : Data × ℕ =>
      Option.casesOn (motive := fun _ => Result) (wordAt a.1 a.2)
        ((none,(separator a.1 (r a)).map (fun v => (r a,v))) : Result)
          (fun w => (some w,none)) :=
    option_casesOn (o := fun a : Data × ℕ => wordAt a.1 a.2)
      (g := fun (_ : Data × ℕ) (w : Word) => ((some w,none) : Result))
      (wordAtP.comp fst snd) ((const none).pair hc)
      ((option_some.comp snd).pair (const none)).to₂
  refine Primrec₂.mk <| (Primrec.ite (okP.comp fst) hf (const (none,none))).of_eq ?_
  intro a
  simp only [maybeAt,r]
  cases wordAt a.1 a.2 <;> rfl

theorem query_computable : Computable query :=
  maybeP.to_comp.comp Computable.id stage_computable

def queryCode : ℕ → Result := onCode query (none,none)
def acceptsCode (x : ℕ) := (queryCode x).1.isSome

theorem queryCode_computable : Computable queryCode :=
  computable_onCode query_computable _

theorem acceptsCode_computable : Computable acceptsCode :=
  option_isSome.to_comp.comp (Computable.fst.comp queryCode_computable)

theorem tape : Tape.TapeFunction (fun a => Encodable.encode (queryCode a)) :=
  Tape.simulate (Computable.encode.comp queryCode_computable)

theorem tape_bool : Tape.Decides acceptsCode := Tape.decide acceptsCode_computable

theorem code_eq (a : Data) : queryCode (Encodable.encode a) = query a := by
  rw [queryCode,onCode,(checked_iff _ a).mpr rfl]

#print axioms tape
#print axioms tape_bool
end XG.Lat.Query
