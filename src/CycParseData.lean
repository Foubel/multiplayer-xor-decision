import CycParse

/-! Inspect the actual fields passed to the solver, independently of
the choice of an algorithm for testing the game. -/

namespace XG.Cyclic.Parse.Decoder
open Bits Bits.Wire

def data {k : ℕ} (s : Game k) : D :=
  D.p (D.p (D.n s.m) (D.p (D.n s.r) (D.n s.h)))
    (D.p (RatPoly.Build.encQ s.q) (encV s.t))

variable (k : ℕ) (w : ℕ → ℕ) (hw : ∀ l, k + 3*l + 8 ≤ w l)

def fields : C (env k w hw) data :=
  let p : Source (env k w hw) id := ⟨fun s => hw s.wire.length, C.input (env k w hw)⟩
  (p.clausesCode.pair (p.modulusCode.pair p.widthCode)).pair
    (p.questionsCode.pair p.targetsCode)

def program : P :=
  .choose (checkCode k w hw).code .zero (fields k w hw).code

theorem program_on_wire (s : Game k) :
    (program k w hw).run (w s.wire.length) (input s.wire) = data s := by
  rw [program,P.run,check_spec]
  simp only [s.valid_wire, decide_true, bit, Bool.toNat_true, D.num, Nat.one_ne_zero, ite_false]
  exact (fields k w hw).spec s

theorem program_invalid (l : List Bool) (h : ¬∃ s : Game k, s.wire = l) :
    (program k w hw).run (w l.length) (input l) = D.n 0 := by
  have hn := mt (valid_iff k l).mp h
  rw [program, P.run, check_spec, decide_eq_false hn]
  rfl

theorem program_spec (l : List Bool) :
    (program k w hw).run (w l.length) (input l) =
      if h : valid k l then data (build k l h) else D.n 0 := by
  split
  · rename_i h
    have H := program_on_wire k w hw (build k l h)
    rwa [wire_build] at H
  · rename_i h
    exact program_invalid k w hw l (mt (valid_iff k l).mpr h)

def parse (k : ℕ) (l : List Bool) : D :=
  (program k (fun n => k+3*n+8) (fun _ => le_rfl)).run (k+3*l.length+8) (input l)

theorem parse_on_wire {k : ℕ} (s : Game k) : parse k s.wire = data s :=
  program_on_wire k (fun n => k+3*n+8) (fun _ => le_rfl) s

theorem same_data {k : ℕ} {s u : Game k} (h : s.wire = u.wire) : data s = data u :=
  (parse_on_wire s).symm.trans ((congrArg (parse k) h).trans (parse_on_wire u))

#print axioms program_spec
#print axioms same_data
end XG.Cyclic.Parse.Decoder
