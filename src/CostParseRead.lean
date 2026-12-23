import CostParseCheck

/- Decode only in the environment of correctly encoded games.
   This supplies exact, untruncated offsets to each binary reader. -/
namespace XG.RatPoly.Parse
open Bits Bits.Wire

variable {ι κ : Type} {g : Env ι} {h : Env κ} {k : ℕ} {S : ι → Game k}

structure Source (g : Env ι) (S : ι → Game k) where
  room : ∀ t, k + 3*(S t).wire.length + 8 ≤ g.w t
  source : C g (fun t => input (S t).wire)

namespace Source

variable (p : Source g S)

def wk {e : κ → ι} (r : Shift g h e) : Source h (fun j => S (e j)) where
  room j := (p.room _).trans_eq (r.eq j)
  source := p.source.wk r

def tape : Tape g k (fun t => (S t).wire) := ⟨p.room,p.source⟩

include p

theorem fits (t : ι) : (S t).wire.length ≤ g.w t := p.tape.tape_le t
theorem fitsM (t : ι) : (S t).m ≤ g.w t := (S t).m_le.trans (p.fits t)
theorem fitsH (t : ι) : (S t).h ≤ g.w t := (S t).h_le.trans (p.fits t)
theorem fitsStride (t : ι) : stride k (S t).h < 2 ^ g.w t := by
  rw [← (S t).h_count]
  exact p.tape.stride_lt t

def widthCode : C g (fun t => D.n (S t).h) :=
  p.tape.widthCode.congr fun t => by rw [Game.h_count]

def clausesCode : C g (fun t => D.n (S t).m) :=
  p.tape.clausesCode.congr fun t => by rw [Game.clauses_wire]

def strideCode : C g (fun t => D.n (stride k (S t).h)) :=
  p.tape.strideCode.congr fun t => by rw [Game.h_count]

def targetIndex (e : ∀ t, Fin (S t).m) (ce : C g (fun t => D.n (e t).val)) :
    C g (fun t => D.n (targetPos k (S t).h (e t).val)) := by
  have hb (t : ι) := ((S t).target_lt (e t)).le.trans (p.fits t)
  have he (t : ι) : (e t).val * stride k (S t).h ≤ g.w t :=
    (Nat.le_add_left _ _).trans (hb t)
  let c : C g (fun t => D.n ((e t).val * stride k (S t).h)) :=
    C.bin .mul ce p.strideCode (fun t => small ((e t).isLt.le.trans (p.fitsM t)))
      p.fitsStride (fun t => small (he t))
  let hd := p.widthCode.nadd (C.one g) (fun t => (Nat.le_add_right _ _).trans (hb t))
  exact hd.nadd c hb

def questionIndex (e : ∀ t, Fin (S t).m) (i : ι → Fin k)
    (ce : C g (fun t => D.n (e t).val)) (ci : C g (fun t => D.n (i t).val)) :
    C g (fun t => D.n (questionPos k (S t).h (e t).val (i t).val)) := by
  have hb (t : ι) : questionPos k (S t).h (e t).val (i t).val ≤ g.w t :=
    (Nat.le_add_right _ _).trans (((S t).question_end (e t) (i t)).trans (p.fits t))
  have hi (t : ι) : (i t).val * (S t).h ≤ g.w t :=
    (Nat.le_add_left _ _).trans (hb t)
  let c : C g (fun t => D.n ((i t).val * (S t).h)) :=
    C.bin .mul ci p.widthCode (fun t => small ((i t).isLt.le.trans (p.tape.k_le t)))
      (fun t => small (p.fitsH t)) (fun t => small (hi t))
  let hd := (p.targetIndex e ce).nadd (C.one g)
    (fun t => (Nat.le_add_right _ _).trans (hb t))
  exact hd.nadd c hb

def targetBit (e : ∀ t, Fin (S t).m) (ce : C g (fun t => D.n (e t).val)) :
    C g (fun t => D.n ((S t).t (e t)).val) :=
  (indexBits (fun t => (S t).wire) (fun t => targetPos k (S t).h (e t).val)
    p.fits (fun t => (S t).target_lt (e t)) p.source (p.targetIndex e ce)).congr
      fun t => congrArg D.n ((S t).read_target (e t))

def question (e : ∀ t, Fin (S t).m) (i : ι → Fin k)
    (ce : C g (fun t => D.n (e t).val)) (ci : C g (fun t => D.n (i t).val)) :
    C g (fun t => D.n ((S t).q (i t) (e t)).val) :=
  (reader (fun t => (S t).wire) (fun t => questionPos k (S t).h (e t).val (i t).val)
    (fun t => (S t).h) p.fits (fun t => (S t).question_end (e t) (i t))
    p.source (p.questionIndex e i ce ci) p.widthCode).congr
      fun t => congrArg D.n ((S t).read_question (e t) (i t))

def targetsCode : C g (fun t => encV (S t).t) :=
  C.tab (fun t => (S t).m) (fun t e => D.n ((S t).t e).val)
    p.fitsM p.clausesCode fun _ r e ce => (p.wk r).targetBit e ce

def questionsCode : C g (fun t => Build.encQ (S t).q) := by
  refine C.tab (fun _ => k)
    (fun t i => D.a (List.ofFn fun e => D.n ((S t).q i e).val))
    p.tape.k_le (Build.lit k p.tape.k_le) ?_
  intro κ h a r i ci
  let p' := p.wk r
  refine C.tab (fun t => (S (a t)).m) (fun t e => D.n ((S (a t)).q (i t) e).val)
    p'.fitsM p'.clausesCode ?_
  intro τ h' b r' e ce
  exact (p'.wk r').question e (fun t => i (b t)) ce (ci.wk r')

end Source
end XG.RatPoly.Parse
