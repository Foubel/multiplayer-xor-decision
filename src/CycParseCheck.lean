import CycParseRead
import CostKernelFinish

/-!
The second validation pass compares the modulus with one and every
target with the modulus. The program enters this pass only on a tape
whose header and length succeeded in the first pass.
-/

namespace XG.Cyclic.Parse
open Bits Bits.Wire

variable {ι : Type} {g : Env ι} {k : ℕ} {l : ι → List Bool}

private def less {x y : ι → ℕ} (cx : C g (fun i => D.n (x i)))
    (cy : C g (fun i => D.n (y i))) (hx : ∀ i, x i < 2 ^ g.w i) (hy : ∀ i, y i < 2 ^ g.w i) :
    C g (fun t => bit (decide (x t < y t))) := by
  let c := C.bin .lt cx cy hx hy (fun i => by
    apply small
    simp only [Op.eval]
    split <;> exact le_trans (by decide) (g.ok _))
  exact c.congr fun t => by by_cases h : x t < y t <;> simp [Op.eval,bit,h]

private theorem all_targets (k : ℕ) (l : List Bool) :
    (List.finRange (clauses k l)).all (fun e => decide (targetValue k l e.val < modulus l)) =
      decide (∀ e < clauses k l, targetValue k l e < modulus l) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_finRange,decide_eq_true_eq,true_implies]
  exact ⟨fun h e he => h ⟨e,he⟩,fun h e => h _ e.isLt⟩

namespace Framed
variable (p : Framed g k l)

def targetsOK : C g (fun t => bit (decide (∀ e < clauses k (l t),
    targetValue k (l t) e < modulus (l t)))) := by
  let L t := List.finRange (clauses k (l t))
  let check t (e : Fin (clauses k (l t))) :=
    decide (targetValue k (l t) e.val < modulus (l t))
  let c := C.foldL (fun _ => RatPoly.Build.encF) (fun _ => bit) L (fun _ => true)
    (fun t b e => b && check t e) (fun t => by simpa [L] using p.clauses_fit t)
    (RatPoly.Build.finRange p.clauses_fit p.clausesCode) (C.one g) (by
      intro κ h a sh u e _ acc ce
      let p' := p.wk sh
      let v := p'.targetCode (fun j => (e j).val) (fun j => (e j).isLt) ce
      let test := less v p'.modulusCode (fun j => p'.read_fit j _) (fun j => p'.read_fit j _)
      let z j := (u j).foldl (fun b i => b && check (a j) i) true
      refine (C.sel (x := fun j => (z j).toNat) acc (C.zero h) test).congr ?_
      intro j
      change (if (z j).toNat = 0 then D.n 0 else bit (check (a j) (e j))) =
        bit (z j && check (a j) (e j))
      cases z j <;> rfl)
  refine c.congr ?_
  intro t
  rw [Bits.Wire.foldAll,Bool.true_and]
  exact congrArg bit (all_targets _ _)

def payloadCode : C g (fun t => bit (decide (payload k (l t)))) := by
  let a := less (C.one g) p.modulusCode
    (fun t => small (le_trans (by decide : 1 ≤ 8) (g.ok t))) (fun t => p.read_fit t _)
  let c := C.sel (x := fun t => (decide (1 < modulus (l t))).toNat) a (C.zero g) p.targetsOK
  exact c.congr fun t => by by_cases h : 1 < modulus (l t) <;> simp [bit,payload,h]

end Framed

def Tape.validCode (p : Tape g k l) : C g (fun t => bit (decide (valid k (l t)))) := by
  let I := {t : ι // shape k (l t)}
  let H : Env I := ⟨fun j => g.w j.val,fun j => g.mem j.val,fun j => g.ok j.val⟩
  let q : Framed H k (fun j => l j.val) :=
    ⟨⟨fun j => p.room j.val,⟨p.source.code,fun j => p.source.spec j.val⟩⟩,fun j => j.property⟩
  refine ⟨.choose p.shapeCode.code .zero q.payloadCode.code,?_⟩
  intro t
  rw [P.run,p.shapeCode.spec]
  by_cases hs : shape k (l t)
  · rw [decide_eq_true hs]
    change q.payloadCode.code.run (g.w t) (g.mem t) = _
    have hc : q.payloadCode.code.run (g.w t) (g.mem t) =
        bit (decide (payload k (l t))) := q.payloadCode.spec ⟨t,hs⟩
    rw [hc]
    simp [valid,hs]
  · simp [valid,hs,bit,P.run,D.num]

#print axioms Tape.validCode
end XG.Cyclic.Parse

