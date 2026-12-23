import CycParseShape
import CostBuildBasic

/-!
Length and header checks for arbitrary tapes. On malformed tapes a
stride may exceed the tape length, but still fits in one word. The
shape test uses only word operations and the initial run of ones.
-/

namespace XG.Cyclic.Parse
open Bits Bits.Wire

variable {ι κ : Type} {g : Env ι} {h : Env κ} {k : ℕ} {l : ι → List Bool}

structure Tape (g : Env ι) (k : ℕ) (l : ι → List Bool) where
  room : ∀ t, k + 3*(l t).length + 8 ≤ g.w t
  source : C g (fun t => input (l t))

namespace Tape
variable (p : Tape g k l)

def wk {e : κ → ι} (r : Shift g h e) : Tape h k (fun j => l (e j)) where
  room j := (p.room _).trans_eq (r.eq j)
  source := p.source.wk r

include p

theorem k_le (t : ι) : k ≤ g.w t := by have := p.room t; omega
theorem tape_le (t : ι) : (l t).length ≤ g.w t := by have := p.room t; omega
theorem count_le (t : ι) : count (l t) ≤ g.w t := (counted _).trans (p.tape_le t)
theorem clauses_fit (t : ι) : clauses k (l t) ≤ g.w t :=
  (clauses_le _ _).trans (p.tape_le t)

theorem start_le (t : ι) : start (count (l t)) ≤ g.w t := by
  have hc : count (l t) ≤ (l t).length := counted _
  have := p.room t
  unfold start
  omega

theorem tail_lt (t : ι) : tailLen (l t) < 2 ^ g.w t :=
  small ((Nat.sub_le _ _).trans (p.tape_le t))

theorem stride_lt (t : ι) : stride k (count (l t)) < 2 ^ g.w t := by
  have hc : count (l t) ≤ (l t).length := counted _
  have he : k + 1 + count (l t) ≤ g.w t := by have := p.room t; omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) he)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self

def widthCode : C g (fun t => D.n (count (l t))) :=
  counter l p.tape_le p.source

def strideCode : C g (fun t => D.n (stride k (count (l t)))) := by
  have hk (t : ι) : k+1 ≤ g.w t := by have := p.room t; omega
  exact C.bin .mul (RatPoly.Build.lit (k+1) hk) p.widthCode
    (fun t => small (hk t)) (fun t => small (p.count_le t)) p.stride_lt

def headerCode : C g (fun t => D.n (count (l t) + 1)) :=
  p.widthCode.nadd (C.one g) (fun t => (Nat.le_add_right _ _).trans (p.start_le t))

def startCode : C g (fun t => D.n (start (count (l t)))) :=
  p.headerCode.nadd p.widthCode p.start_le

def tailCode : C g (fun t => D.n (tailLen (l t))) :=
  C.bin .sub (arrayLength l p.tape_le p.source) p.startCode
    (fun t => small (p.tape_le t)) (fun t => small (p.start_le t)) p.tail_lt

def clausesCode : C g (fun t => D.n (clauses k (l t))) :=
  C.ndiv p.tailCode p.strideCode p.tail_lt p.stride_lt

def shapeCode : C g (fun t => bit (decide (shape k (l t)))) := by
  let cr := C.nmod p.tailCode p.strideCode p.tail_lt p.stride_lt
  let test := C.sel p.widthCode (C.zero g)
    (C.sel p.clausesCode (C.zero g) (C.sel cr (C.one g) (C.zero g)))
  refine test.congr ?_
  intro t
  by_cases hh : count (l t) = 0
  · simp [shape,bit,hh]
  by_cases hm : clauses k (l t) = 0
  · simp [shape,bit,hh,hm]
  by_cases hr : tailLen (l t) % stride k (count (l t)) = 0 <;>
    simp [shape,bit,hh,hm,Nat.pos_of_ne_zero hh,Nat.pos_of_ne_zero hm,hr]

end Tape
end XG.Cyclic.Parse

