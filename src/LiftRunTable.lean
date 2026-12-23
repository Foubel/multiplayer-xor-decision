import LiftRunPrimitive
import WirePoint

/-! A table, a requested depth and a signed word. The raw format has
no target labels. The dummy bits supplied to the shared wire library
allow its shape checks and question lookups to be reused. -/
namespace XG.LiftRun
open Wire (Word erase)

abbrev Raw := ℕ × ℕ × ℕ × ℕ × List (List ℕ) × Word

variable {k m n : ℕ}

def pack (q : Table k m n) (t : ℕ) (w : Letters m) : Raw :=
  (k,m,n,t,List.ofFn (fun i => List.ofFn (fun e => (q i e).val)),w.map erase)

def Solves (q : Table k m n) (t : ℕ) (w v : Letters m) : Prop :=
  deep t (FreeGroup.mk v) ∧
  ∀ i, FreeGroup.map (q i) (FreeGroup.mk v) = FreeGroup.map (q i) (FreeGroup.mk w)

variable (a : Raw)

def target : ℕ := a.2.2.2.1
def source : Word := a.2.2.2.2.2

abbrev data : Wire.Raw :=
  (a.1,a.2.1,a.2.2.1,a.2.2.2.2.1,(List.range a.2.1).map fun _ => false)

def Legal (v : Word) : Prop := ∀ u ∈ v, u.1 < a.2.1

def OK : Prop := 2 ≤ target a ∧ Wire.OK (data a) ∧ Legal a (source a)

def Good (v : Word) : Prop :=
  Legal a v ∧
  (∀ i < a.1, FreeGroup.reduce (Wire.read (data a) v i) =
    FreeGroup.reduce (Wire.read (data a) (source a) i)) ∧
  depth (target a) v = true

instance (v : Word) : Decidable (Legal a v) := by unfold Legal; infer_instance
instance : Decidable (OK a) := by unfold OK; infer_instance
instance (v : Word) : Decidable (Good a v) := by unfold Good; infer_instance

theorem legal_map (v : Letters a.2.1) : Legal a (v.map erase) := by
  intro u hu
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  exact x.1.isLt

def typed {v : Word} (h : Legal a v) : Letters a.2.1 :=
  v.attach.map fun x => (⟨x.val.1,h _ x.property⟩,x.val.2)

theorem erase_typed {v : Word} (h : Legal a v) : (typed a h).map erase = v := by
  rw [typed,List.map_map]
  change (v.attach.map (fun x => id x.val)) = v
  rw [List.attach_map_val,List.map_id]

theorem projected (h : Wire.OK (data a)) (v : Letters a.2.1) (i : Fin a.1) :
    FreeGroup.mk (Wire.read (data a) (v.map erase) i) =
      FreeGroup.map Fin.val (FreeGroup.map (Wire.table (data a) h i) (FreeGroup.mk v)) := by
  simp only [Wire.read,List.map_map,FreeGroup.map.mk]
  rfl

theorem good_iff (h : OK a) (w : Letters a.2.1) (hw : w.map erase = source a)
    (v : Letters a.2.1) :
    Good a (v.map erase) ↔ Solves (Wire.table (data a) h.2.1) (target a) w v := by
  have ht := h.1
  rw [Good,and_iff_right (legal_map a v),depth_erase (by omega : 0 < target a),
    and_comm,Solves]
  conv_lhs => rw [← hw]
  apply and_congr_right'
  constructor
  · intro hs i
    have e := FreeGroup.reduce.exact (hs i i.isLt)
    rw [projected a h.2.1,projected a h.2.1] at e
    exact FreeGroup.map_injective Fin.val_injective e
  · intro hs i hi
    let j : Fin a.1 := ⟨i,hi⟩
    apply FreeGroup.reduce.sound
    rw [projected a h.2.1 v j,projected a h.2.1 w j,hs]

variable (q : Table k m n) (t : ℕ) (w : Letters m)

theorem data_pack : data (pack q t w) = Wire.pack q (fun _ => 0) := by
  simp only [data,pack,Wire.pack,Wire.range_map,Wire.bit_zero]

theorem pack_ok (ht : 2 ≤ t) : OK (pack q t w) := by
  refine ⟨ht,?_,legal_map (pack q t w) w⟩
  rw [data_pack]
  exact Wire.pack_ok _ _

theorem table_pack (h : Wire.OK (data (pack q t w))) :
    Wire.table (data (pack q t w)) h = q := by
  funext i e
  apply Fin.ext
  exact Wire.ask_pack q (fun _ => 0) i e

theorem good_pack (ht : 2 ≤ t) (v : Letters m) :
    Good (pack q t w) (v.map erase) ↔ Solves q t w v := by
  have e := good_iff _ (pack_ok q t w ht) w rfl v
  rw [table_pack] at e
  exact e

namespace PR
open Primrec

theorem targetP : Primrec target := fst.comp (snd.comp (snd.comp snd))

theorem sourceP : Primrec source := snd.comp (snd.comp (snd.comp (snd.comp snd)))

theorem dataP : Primrec data := by
  unfold data
  exact fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair
    ((fst.comp (snd.comp (snd.comp (snd.comp snd)))).pair
      (list_map (list_range.comp (fst.comp snd)) (const false).to₂))))

theorem legalP : PrimrecRel Legal := by
  change PrimrecPred (fun z : Raw × Word => Legal z.1 z.2)
  unfold Legal
  exact Wire.PR.allIn snd (nat_lt.comp (fst.comp snd) (fst.comp (snd.comp (fst.comp fst))))

theorem okP : PrimrecPred OK :=
  .and (nat_le.comp (const 2) targetP)
    (.and (Wire.PR.okP.comp dataP) (legalP.comp Primrec.id sourceP))

theorem goodP : PrimrecRel Good := by
  change PrimrecPred (fun z : Raw × Word => Good z.1 z.2)
  unfold Good
  refine .and (legalP.comp fst snd) (.and ?_
    (Primrec.eq.comp (primrec_depth.comp (targetP.comp fst) snd) (const true)))
  apply Wire.PR.bounded (fst.comp fst)
  exact Primrec.eq.comp
    (Wire.PR.reduceP.comp (Wire.PR.readP (dataP.comp (fst.comp fst)) (snd.comp fst) snd))
    (Wire.PR.reduceP.comp (Wire.PR.readP (dataP.comp (fst.comp fst)) (sourceP.comp (fst.comp fst)) snd))

end PR

#print axioms good_pack
#print axioms PR.goodP

end XG.LiftRun
