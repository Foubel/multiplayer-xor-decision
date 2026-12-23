import CycParseRead

/-! Supply the solver with m, r, h and the two decoded arrays. -/
namespace XG.Cyclic.Parse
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

def framed : Framed g k (fun t => (S t).wire) :=
  ⟨⟨p.room,p.source⟩,fun t => (S t).shape_wire⟩

include p

theorem fitsM (t : ι) : (S t).m ≤ g.w t := (S t).m_le.trans (p.framed.tape_le t)

def clausesCode : C g (fun t => D.n (S t).m) :=
  p.framed.clausesCode.congr fun t => by rw [Game.clauses_wire]

def modulusCode : C g (fun t => D.n (S t).r) :=
  p.framed.modulusCode.congr fun t => by rw [Game.modulus_wire]

def widthCode : C g (fun t => D.n (S t).h) :=
  p.framed.widthCode.congr fun t => by rw [Game.h_count]

def target (e : ∀ t, Fin (S t).m) (ce : C g (fun t => D.n (e t).val)) :
    C g (fun t => D.n ((S t).t (e t)).val) :=
  (p.framed.targetCode (fun t => (e t).val)
    (fun t => by rw [Game.clauses_wire]; exact (e t).isLt) ce).congr
    fun t => congrArg D.n ((S t).targetValue_wire (e t))

def question (e : ∀ t, Fin (S t).m) (i : ι → Fin k)
    (ce : C g (fun t => D.n (e t).val)) (ci : C g (fun t => D.n (i t).val)) :
    C g (fun t => D.n ((S t).q (i t) (e t)).val) :=
  (p.framed.questionCode (fun t => (e t).val) i
    (fun t => by rw [Game.clauses_wire]; exact (e t).isLt) ce ci).congr
    fun t => by rw [Game.h_count,Game.read_question]

def targetsCode : C g (fun t => encV (S t).t) :=
  C.tab (fun t => (S t).m) (fun t e => D.n ((S t).t e).val)
    p.fitsM p.clausesCode fun _ r e ce => (p.wk r).target e ce

def questionsCode : C g (fun t => RatPoly.Build.encQ (S t).q) := by
  refine C.tab (fun _ => k)
    (fun t i => D.a (List.ofFn fun e => D.n ((S t).q i e).val))
    p.framed.k_le (RatPoly.Build.lit k p.framed.k_le) ?_
  intro κ h a r i ci
  let p' := p.wk r
  refine C.tab (fun t => (S (a t)).m) (fun t e => D.n ((S (a t)).q (i t) e).val)
    p'.fitsM p'.clausesCode ?_
  intro τ h' b r' e ce
  exact (p'.wk r').question e (fun t => i (b t)) ce (ci.wk r')

end Source
end XG.Cyclic.Parse

