import CycParseTape

/-!
Field readers available as soon as the shape test succeeds. They are
shared by the range check on target values and the solver input.
-/

namespace XG.Cyclic.Parse
open Bits Bits.Wire

variable {ι κ : Type} {g : Env ι} {h : Env κ} {k : ℕ} {l : ι → List Bool}

structure Framed (g : Env ι) (k : ℕ) (l : ι → List Bool) extends Tape g k l where
  good : ∀ t, shape k (l t)

namespace Framed
variable (p : Framed g k l)

def wk {e : κ → ι} (r : Shift g h e) : Framed h k (fun j => l (e j)) where
  toTape := p.toTape.wk r
  good j := p.good (e j)

include p

theorem read_fit (t : ι) (pos : ℕ) : read (l t) pos (count (l t)) < 2 ^ g.w t :=
  (RatPoly.Parse.read_lt _ _ _).trans_le (Nat.pow_le_pow_right (by decide) (p.count_le t))

def modulusCode : C g (fun t => D.n (modulus (l t))) :=
  reader l (fun t => count (l t)+1) (fun t => count (l t)) p.tape_le
    (fun t => (p.good t).start_le) p.source p.headerCode p.widthCode

def targetIndex (e : ι → ℕ) (he : ∀ t, e t < clauses k (l t))
    (ce : C g (fun t => D.n (e t))) :
    C g (fun t => D.n (targetPos k (count (l t)) (e t))) := by
  have hb (t : ι) : targetPos k (count (l t)) (e t) ≤ g.w t :=
    (Nat.le_add_right _ _).trans (((p.good t).target_end (he t)).trans (p.tape_le t))
  have hs (t : ι) : e t * stride k (count (l t)) ≤ g.w t :=
    (Nat.le_add_left _ _).trans (hb t)
  let c : C g (fun t => D.n (e t * stride k (count (l t)))) :=
    C.bin .mul ce p.strideCode (fun t => small ((he t).le.trans (p.clauses_fit t)))
      p.stride_lt (fun t => small (hs t))
  exact p.startCode.nadd c hb

def questionIndex (e : ι → ℕ) (i : ι → Fin k) (he : ∀ t, e t < clauses k (l t))
    (ce : C g (fun t => D.n (e t))) (ci : C g (fun t => D.n (i t).val)) :
    C g (fun t => D.n (questionPos k (count (l t)) (e t) (i t).val)) := by
  have hb (t : ι) : questionPos k (count (l t)) (e t) (i t).val ≤ g.w t :=
    (Nat.le_add_right _ _).trans (((p.good t).question_end (he t) (i t)).trans (p.tape_le t))
  have hi (t : ι) : (i t).val * count (l t) ≤ g.w t :=
    (Nat.le_add_left _ _).trans (hb t)
  let c : C g (fun t => D.n ((i t).val * count (l t))) :=
    C.bin .mul ci p.widthCode (fun t => small ((i t).isLt.le.trans (p.k_le t)))
      (fun t => small (p.count_le t)) (fun t => small (hi t))
  let hd := (p.targetIndex e he ce).nadd p.widthCode
    (fun t => (Nat.le_add_right _ _).trans (hb t))
  exact hd.nadd c hb

def targetCode (e : ι → ℕ) (he : ∀ t, e t < clauses k (l t))
    (ce : C g (fun t => D.n (e t))) :
    C g (fun t => D.n (targetValue k (l t) (e t))) :=
  reader l (fun t => targetPos k (count (l t)) (e t)) (fun t => count (l t))
    p.tape_le (fun t => (p.good t).target_end (he t)) p.source
    (p.targetIndex e he ce) p.widthCode

def questionCode (e : ι → ℕ) (i : ι → Fin k) (he : ∀ t, e t < clauses k (l t))
    (ce : C g (fun t => D.n (e t))) (ci : C g (fun t => D.n (i t).val)) :
    C g (fun t => D.n (read (l t) (questionPos k (count (l t)) (e t) (i t).val)
      (count (l t)))) :=
  reader l (fun t => questionPos k (count (l t)) (e t) (i t).val) (fun t => count (l t))
    p.tape_le (fun t => (p.good t).question_end (he t) (i t)) p.source
    (p.questionIndex e i he ce ci) p.widthCode

end Framed
end XG.Cyclic.Parse

