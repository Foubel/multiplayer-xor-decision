import StreamReaders
import CycBinary
import CycSearchCode

/-! The RAM predicate, including rejection of malformed inputs, is
uniformly primitive recursive in the arity and the literal input bits.
The proof evaluates a second algorithm on the same strings. -/
namespace XG.Stream.Residues
open Bits.Wire Primrec Cyclic.Parse

theorem strideP {A : Type} [Primcodable A] {k h : A → ℕ} (hk : Primrec k) (hh : Primrec h) :
    Primrec fun a => stride (k a) (h a) :=
  nat_mul.comp (nat_add.comp hk (.const 1)) hh

theorem startP : Primrec start := nat_add.comp (nat_add.comp .id (.const 1)) .id

theorem tailP : Primrec tailLen :=
  nat_sub.comp list_length (startP.comp countP)

theorem clausesP : Primrec₂ clauses := by
  have p : Primrec (fun z : ℕ × List Bool => clauses z.1 z.2) :=
    nat_div.comp (tailP.comp snd) (strideP fst (countP.comp snd))
  exact p.to₂

theorem shapeP : PrimrecRel shape := by
  have p : PrimrecPred (fun z : ℕ × List Bool => shape z.1 z.2) :=
    .and (nat_lt.comp (.const 0) (countP.comp snd))
      (.and (nat_lt.comp (.const 0) (clausesP.comp fst snd))
        (Primrec.eq.comp (nat_mod.comp (tailP.comp snd) (strideP fst (countP.comp snd))) (.const 0)))
  exact p

variable {A : Type} [Primcodable A] {k e i : A → ℕ} {l : A → List Bool}

theorem targetP (hk : Primrec k) (hl : Primrec l) (he : Primrec e) :
    Primrec fun a => targetPos (k a) (count (l a)) (e a) :=
  nat_add.comp (startP.comp (countP.comp hl))
    (nat_mul.comp he (strideP hk (countP.comp hl)))

theorem questionP (hk : Primrec k) (hl : Primrec l) (he : Primrec e) (hi : Primrec i) :
    Primrec fun a => questionPos (k a) (count (l a)) (e a) (i a) :=
  nat_add.comp (nat_add.comp (targetP hk hl he) (countP.comp hl)) (nat_mul.comp hi (countP.comp hl))

theorem modulusP : Primrec modulus :=
  readP .id (nat_add.comp countP (.const 1)) countP

theorem labelP (hk : Primrec k) (hl : Primrec l) (he : Primrec e) :
    Primrec fun a => targetValue (k a) (l a) (e a) :=
  readP hl (targetP hk hl he) (countP.comp hl)

theorem validP : PrimrecRel valid := by
  suffices hh : PrimrecPred (fun z : ℕ × List Bool => valid z.1 z.2) from hh
  refine .and (shapeP.comp fst snd)
    (.and (nat_lt.comp (.const 1) (modulusP.comp snd)) ?_)
  apply Wire.PR.bounded (clausesP.comp fst snd)
  exact nat_lt.comp (labelP (fst.comp fst) (snd.comp fst) snd) (modulusP.comp (snd.comp fst))

def raw (k : ℕ) (l : List Bool) : Cyclic.Code.Raw :=
  (k,clauses k l,2^count l,modulus l,
    tab k fun i => tab (clauses k l) fun e =>
      read l (questionPos k (count l) e i) (count l),
    tab (clauses k l) fun e => targetValue k l e)

theorem rawP : Primrec₂ raw := by
  suffices hh : Primrec fun a : ℕ × List Bool => raw a.1 a.2 from hh.to₂
  unfold raw
  refine fst.pair ((clausesP.comp fst snd).pair
    ((powers.comp (.const 2) (countP.comp snd)).pair ((modulusP.comp snd).pair (Primrec.pair ?_ ?_))))
  · apply tabP fst
    apply tabP (clausesP.comp (fst.comp fst) (snd.comp fst))
    exact readP (snd.comp (fst.comp fst)) (questionP (fst.comp (fst.comp fst))
      (snd.comp (fst.comp fst)) snd (snd.comp fst)) (countP.comp (snd.comp (fst.comp fst)))
  · apply tabP (clausesP.comp fst snd)
    exact labelP (fst.comp fst) (snd.comp fst) snd

theorem raw_build (k : ℕ) (l : List Bool) (h : valid k l) :
    raw k l = Cyclic.Code.pack (build k l h).q (build k l h).t := by
  have he (e : Fin (clauses k l)) :
      ((targetValue k l e.val : ZMod (modulus l))).val = targetValue k l e.val := by
    let : NeZero (modulus l) := ⟨by have := h.2.1; omega⟩
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (h.2.2 _ e.isLt)]
  simp only [raw,Cyclic.Code.pack,build,tab_eq,he]

def run (k : ℕ) (l : List Bool) := if valid k l then Cyclic.Code.decideRaw (raw k l) else false

theorem runP : Primrec₂ run := by
  suffices hh : Primrec fun a : ℕ × List Bool => run a.1 a.2 from hh.to₂
  exact Primrec.ite (validP.comp fst snd)
    (Cyclic.Code.raw_primrec.comp (rawP.comp fst snd)) (.const false)

open Cyclic.Compile in
theorem run_eq (k : ℕ) (l : List Bool) : run k l = execute k l := by
  rw [run,execute_eq]
  by_cases hv : valid k l
  · rw [ite_eq_left hv,raw_build k l hv]
    have hc := correct (build k l hv)
    rw [wire_build] at hc
    rw [hc]
    rw [← Cyclic.Code.code_eq]
    exact Cyclic.Code.code_decision _ _ (build k l hv).hr
  · rw [ite_eq_right hv,invalid l (mt (valid_iff _ _).mpr hv)]

theorem ram_primrec : Primrec₂ Cyclic.Compile.execute :=
  runP.of_eq run_eq

#print axioms ram_primrec
end XG.Stream.Residues
