import CycParseSource
import CycParseCheck
import CycParseValid

/- A fixed program at each arity. The checked branch is composed with
   a solver receiving m, r, h and the two arrays. -/
namespace XG.Cyclic.Parse
open Bits Bits.Wire

variable (k : ℕ) (w : ℕ → ℕ) (hw : ∀ l, k + 3*l + 8 ≤ w l)

def tapeEnv : Env (List Bool) where
  w l := w l.length
  mem l := input l
  ok _ := (Nat.le_add_left _ _).trans (hw _)

def checkCode : C (tapeEnv k w hw) (fun l => bit (decide (valid k l))) :=
  (show Tape (tapeEnv k w hw) k id from
    ⟨fun l => hw l.length, C.input (tapeEnv k w hw)⟩).validCode

theorem check_spec (l : List Bool) :
    (checkCode k w hw).code.run (w l.length) (input l) = bit (decide (valid k l)) :=
  (checkCode k w hw).spec l

variable (f : Game k → Bool) (solve : Solve k w hw f)

def solved : C (env k w hw) (fun s => D.n (f s).toNat) :=
  let p : Source (env k w hw) id := ⟨fun s => hw s.wire.length, C.input (env k w hw)⟩
  solve p.clausesCode p.modulusCode p.widthCode p.questionsCode p.targetsCode

def program : P :=
  .choose (checkCode k w hw).code .zero (solved k w hw f solve).code

theorem program_on_wire (s : Game k) :
    (program k w hw f solve).run (w s.wire.length) (input s.wire) = D.n (f s).toNat := by
  rw [program, P.run, check_spec]
  simp only [s.valid_wire, decide_true, bit, Bool.toNat_true, D.num, Nat.one_ne_zero, ite_false]
  exact (solved k w hw f solve).spec s

theorem program_invalid (l : List Bool) (h : ¬∃ s : Game k, s.wire = l) :
    (program k w hw f solve).run (w l.length) (input l) = D.n 0 := by
  have hn := mt (valid_iff k l).mp h
  rw [program, P.run, check_spec, decide_eq_false hn]
  rfl

def answer (k : ℕ) (f : Game k → Bool) (l : List Bool) : Bool :=
  if h : valid k l then f (build k l h) else false

theorem program_spec (l : List Bool) :
    (program k w hw f solve).run (w l.length) (input l) = D.n (answer k f l).toNat := by
  unfold answer
  split
  · rename_i h
    have H := program_on_wire k w hw f solve (build k l h)
    rwa [wire_build] at H
  · rename_i h
    exact program_invalid k w hw f solve l (mt (valid_iff k l).mpr h)

def checked : C (tapeEnv k w hw) (fun l => D.n (answer k f l).toNat) :=
  ⟨program k w hw f solve, program_spec k w hw f solve⟩

theorem program_iff (l : List Bool) :
    (program k w hw f solve).run (w l.length) (input l) = D.n 1 ↔
      ∃ s : Game k, s.wire = l ∧ f s = true := by
  constructor
  · intro h
    by_cases hv : ∃ s : Game k, s.wire = l
    · obtain ⟨s, rfl⟩ := hv
      refine ⟨s, rfl, ?_⟩
      rw [program_on_wire] at h
      cases he : f s <;> simp [he] at h ⊢
    · rw [program_invalid k w hw f solve l hv] at h
      simp at h
  · rintro ⟨s, rfl, hf⟩
    rw [program_on_wire, hf]
    rfl

include solve in
theorem answer_on_wire (s : Game k) : answer k f s.wire = f s := by
  have he := (program_spec k w hw f solve s.wire).symm.trans (program_on_wire k w hw f solve s)
  cases hg : answer k f s.wire <;> cases hf : f s <;> simp_all only [Bool.toNat_false,
    Bool.toNat_true,D.n.injEq,zero_ne_one,one_ne_zero]

theorem answer_invalid (l : List Bool) (h : ¬∃ s : Game k, s.wire = l) :
    answer k f l = false := by
  rw [answer,dite_eq_right (mt (valid_iff k l).mp h)]

include solve in
theorem answer_iff (l : List Bool) :
    answer k f l = true ↔ ∃ s : Game k, s.wire = l ∧ f s = true := by
  rw [← program_iff k w hw f solve,program_spec]
  cases answer k f l <;> simp

#print axioms program_on_wire
#print axioms program_invalid
#print axioms program_spec
#print axioms program_iff

end XG.Cyclic.Parse
