import LiftAny
import Pointed

/-! Effective pointed tables. Raw question 0 means erasure, positive
questions stand for the corresponding successors. The third naturals
in both a raw pointed table and its expansion include the origin. -/
namespace XG.Marked
open XG.LiftRun
open Wire (Word)
abbrev Table (k m n : ℕ) := Pointed.Table k (Fin m) (fun _ => Fin n)
variable {k m n : ℕ}

def tag {s : ℕ} : Option (Fin s) → Fin (s+1)
  | none => 0
  | some i => i.succ

def base (q : Table k m n) : XG.Table k m (n+1) := fun i e => tag (q i e)

def grow (q : Table k m n) : XG.Table k (m+1) (n+1) :=
  fun i => Fin.cases 0 (base q i)

def wrap (w : Letters m) : Letters (m+1) :=
  w.flatMap fun p => if p.2 then [(p.1.succ,true),(0,false)] else [(0,true),(p.1.succ,false)]

def rawWrap (w : Word) : Word :=
  w.flatMap fun p => if p.2 then [(p.1+1,true),(0,false)] else [(0,true),(p.1+1,false)]

def growRaw (a : Raw) : Raw :=
  (a.1,a.2.1+1,a.2.2.1,target a,a.2.2.2.2.1.map (0 :: ·),rawWrap (source a))

def input (q : Table k m n) (t : ℕ) (w : Letters m) : Raw := pack (base q) t w

def Valid (a : Raw) : Prop := 0 < a.2.2.1 ∧ OK a
instance (a : Raw) : Decidable (Valid a) := by unfold Valid; infer_instance

def Solves (q : Table k m n) (t : ℕ) (w v : Letters m) : Prop :=
  deep t (FreeGroup.mk v) ∧ ∀ i, Pointed.read q i (FreeGroup.mk v) =
    Pointed.read q i (FreeGroup.mk w)

def Matches (a : Raw) (v : Word) : Prop := Legal a v ∧ Good (growRaw a) (rawWrap v)
instance (a : Raw) (v : Word) : Decidable (Matches a v) := by unfold Matches; infer_instance

end XG.Marked
