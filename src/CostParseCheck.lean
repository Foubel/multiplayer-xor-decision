import CostParseShape
import CostBuildBasic

/- Recognize the format before using any field offset. In particular,
   a candidate stride may exceed the tape length on a malformed tape. -/
namespace XG.RatPoly.Parse
open Bits Bits.Wire

variable {ι : Type} {g : Env ι} {k : ℕ} {l : ι → List Bool}

structure Tape (g : Env ι) (k : ℕ) (l : ι → List Bool) where
  room : ∀ t, k + 3*(l t).length + 8 ≤ g.w t
  source : C g (fun t => input (l t))

namespace Tape
variable (p : Tape g k l)

include p

theorem k_le (t : ι) : k ≤ g.w t := by have := p.room t; omega
theorem tape_le (t : ι) : (l t).length ≤ g.w t := by have := p.room t; omega
theorem count_le (t : ι) : count (l t) ≤ g.w t := (counted _).trans (p.tape_le t)
theorem tail_lt (t : ι) : tailLen (l t) < 2 ^ g.w t :=
  small ((Nat.sub_le _ _).trans (p.tape_le t))

theorem stride_lt (t : ι) : stride k (count (l t)) < 2 ^ g.w t := by
  have hc : count (l t) ≤ (l t).length := counted _
  have he : k + count (l t) < g.w t := by have := p.room t; omega
  have hm : k * count (l t) < 2 ^ (k + count (l t)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self Nat.lt_two_pow_self
  have hx := Nat.pow_lt_pow_right (show 1 < 2 by decide) he
  unfold stride
  omega

def widthCode : C g (fun t => D.n (count (l t))) :=
  counter l p.tape_le p.source

def strideCode : C g (fun t => D.n (stride k (count (l t)))) := by
  have hm (t : ι) : k * count (l t) < 2 ^ g.w t :=
    (Nat.le_add_left _ _).trans_lt (p.stride_lt t)
  let c : C g (fun t => D.n (k * count (l t))) :=
    C.bin .mul (Build.lit k p.k_le) p.widthCode
      (fun t => small (p.k_le t)) (fun t => small (p.count_le t)) hm
  exact C.bin .add (C.one g) c (fun t => small (by have := g.ok t; omega)) hm p.stride_lt

def tailCode : C g (fun t => D.n (tailLen (l t))) := by
  have hi (t : ι) : count (l t) + 1 ≤ g.w t := by
    have hc : count (l t) ≤ (l t).length := counted _
    have := p.room t
    omega
  exact C.bin .sub (arrayLength l p.tape_le p.source) (p.widthCode.nadd (C.one g) hi)
    (fun t => small (p.tape_le t)) (fun t => small (hi t)) p.tail_lt

def clausesCode : C g (fun t => D.n (clauses k (l t))) :=
  C.ndiv p.tailCode p.strideCode p.tail_lt p.stride_lt

def validCode : C g (fun t => bit (decide (valid k (l t)))) := by
  let cr := C.nmod p.tailCode p.strideCode p.tail_lt p.stride_lt
  let check := C.sel p.widthCode (C.zero g)
    (C.sel p.clausesCode (C.zero g) (C.sel cr (C.one g) (C.zero g)))
  refine check.congr ?_
  intro t
  by_cases hh : count (l t) = 0
  · simp [valid, bit, hh]
  by_cases hm : clauses k (l t) = 0
  · simp [valid, bit, hh, hm]
  by_cases hr : tailLen (l t) % stride k (count (l t)) = 0 <;>
    simp [valid, bit, hh, hm, Nat.pos_of_ne_zero hh, Nat.pos_of_ne_zero hm, hr]

end Tape
end XG.RatPoly.Parse
