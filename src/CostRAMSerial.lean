import CostRAMProbes

/-!
A serial alternative for reading the answer from the bit image.
Each slot is scanned in order. A seven-state automaton stores its
numeric value capped at six, which suffices to recognize tags 1 and 5.
The slot count and the slot width control two bounded loops.
-/

namespace Bits.Serial
open Wire Storage

def advance (q : Fin 7) (b : Bool) : Fin 7 :=
  ⟨min 6 (q.val + q.val + b.toNat), by omega⟩

theorem advance_value (q : Fin 7) (b : Bool) (x : ℕ) (h : q.val = min 6 x) :
    (advance q b).val = min 6 (feed x b) := by
  simp only [advance,feed]
  omega

/-- One step reads a bit, updates the state and advances.
A missing bit has the same zero default as the random-access reader. -/
def scan : ℕ → Fin 7 → List Bool → (Fin 7 × List Bool) × ℕ
  | 0, q, t => ((q,t),1)
  | k+1, q, t =>
    let r := scan k (advance q (t.head?.getD false)) t.tail
    (r.1,r.2+6)

theorem take_succ (k i : ℕ) (t : List Bool) :
    takeBits t i (k+1) = t[i]?.getD false :: takeBits t (i+1) k := by
  unfold takeBits
  rw [List.ofFn_succ]
  simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
  congr 1
  apply congrArg List.ofFn
  funext j
  rw [show i+(j.val+1) = i+1+j.val by omega]

theorem scan_spec (k i : ℕ) (t : List Bool) (q : Fin 7) (x : ℕ) (h : q.val = min 6 x) :
    (scan k q (t.drop i)).1.1.val = min 6 ((takeBits t i k).foldl feed x) ∧
    (scan k q (t.drop i)).1.2 = t.drop (i+k) ∧
    (scan k q (t.drop i)).2 = 1+6*k := by
  induction k generalizing i q x with
  | zero => simp [scan,takeBits,h]
  | succ k ih =>
    obtain ⟨hv,ht,hc⟩ := ih (i+1) _ _ (advance_value q (t[i]?.getD false) x h)
    simp only [scan,List.head?_drop,List.tail_drop,take_succ,List.foldl_cons,hv,ht,hc,
      show i+1+k = i+(k+1) by omega]
    exact ⟨trivial,trivial,by omega⟩

/-- The extra 8k+4 per discarded slot allows rewinding the width markers
and decrementing a slot counter stored in k bits. -/
def skip (k : ℕ) : ℕ → List Bool → List Bool × ℕ
  | 0, t => (t,1)
  | a+1, t =>
    let r := scan k 0 t
    let s := skip k a r.1.2
    (s.1, s.2 + r.2 + 8*k+4)

theorem skip_spec (k a : ℕ) (t : List Bool) :
    (skip k a t).1 = t.drop (a*k) ∧ (skip k a t).2 = 1+a*(14*k+5) := by
  induction a generalizing t with
  | zero => simp [skip]
  | succ a ih =>
    have h := scan_spec k 0 t 0 0 rfl
    simp only [List.drop_zero,Nat.zero_add] at h
    simp only [skip,h.2.1,h.2.2,(ih (t.drop k)).1,(ih (t.drop k)).2,List.drop_drop,Nat.succ_mul]
    rw [Nat.add_comm k (a*k)]
    exact ⟨rfl,by omega⟩

def reply (k a : ℕ) (t : List Bool) : Bool × ℕ :=
  let z := skip k a t
  let u := scan k 0 z.1
  let v := scan k 0 u.1.2
  (decide (u.1.1.val = 1 ∧ v.1.1.val = 5), z.2 + u.2 + v.2 + 8)

theorem reply_spec (k a : ℕ) (t : List Bool) :
    (reply k a t).1 = BinaryIO.readReply (peek k t) a ∧
    (reply k a t).2 = 1+a*(14*k+5)+(1+6*k)+(1+6*k)+8 := by
  have ha := skip_spec k a t
  have hu := scan_spec k (a*k) t 0 0 rfl
  have hv := scan_spec k ((a+1)*k) t 0 0 rfl
  rw [Nat.succ_mul] at hv
  simp only [reply,ha.1,ha.2,hu.1,hu.2.1,hu.2.2,hv.1,hv.2.2, BinaryIO.readReply,peek,
    Wire.read,Wire.decode,Nat.succ_mul]
  refine ⟨?_,trivial⟩
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

theorem reply_cost {k a b : ℕ} (hk : k ≤ b) (ha : a ≤ b) (hb : 8 ≤ b) (t : List Bool) :
    (reply k a t).2 ≤ 32*b^2 := by
  rw [(reply_spec k a t).2]
  have h := Nat.mul_le_mul ha (show 14*k+5 ≤ 14*b+5 by omega)
  nlinarith

theorem root_range (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    (report p w l hw).root < RAM.width p w (Wire.input l) ∧
    (report p w l hw).root < 2 ^ slot p w := by
  have hw' : 8 ≤ w := by omega
  have hx := input_ok w l hw'
  let r := RAM.execute p w hw' (Wire.input l) hx
  have hr : r.out.addr < r.heap.next := r.out.range
  have hc : r.heap.next + RAM.nodes p + RAM.library w + RAM.cap w p + w ≤
      RAM.width p w (Wire.input l) := RAM.regions p w hw' (Wire.input l) hx
  have h : (report p w l hw).root < RAM.width p w (Wire.input l) :=
    show r.out.addr < _ by omega
  have hs : RAM.width p w (Wire.input l) ≤ (2*w)^(RAM.rank p+2) :=
    (RAM.width_bound p w hw' _).trans (Nat.pow_le_pow_left (by have := cells_fit w l hw; omega) _)
  have he := capacity p hw'
  exact ⟨h,h.trans_le (hs.trans (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans he.le))⟩

variable (p : P) (A B : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ A * (l.length+2)^B)

def readRun : Bool × ℕ :=
  let r := BinaryIO.execute p A B l hw
  let k := BinaryIO.slotWidth p A B l
  reply k r.root (tape k (words r.events))

theorem readRun_eq : (readRun p A B l hw).1 = BinaryIO.answer p A B l hw :=
  (reply_spec _ _ _).1

theorem readRun_cost : (readRun p A B l hw).2 ≤
    32 * RAM.width p (A * (l.length+2)^B) (Wire.input l) ^ 2 := by
  simp only [readRun,BinaryIO.exec_eq,BinaryIO.slot_eq]
  exact reply_cost (slot_le _ _ _) (root_range p _ l hw).1.le
    (by unfold RAM.width; omega) _

/-- Cost with the two direct root probes replaced by a single forward
sweep. This is an alternative charging rule for the output only. -/
def extra :=
  (BinaryIO.loadBits l).2 + 2 + (BinaryIO.ticks A B l).2 +
    (BinaryIO.slotTicks p (BinaryIO.ticks A B l).1).2 + (readRun p A B l hw).2

private theorem estimates {b l x y z : ℕ} (hb : 8 ≤ b) (hl : l ≤ b)
    (hx : x ≤ 15*b^2) (hy : y ≤ 16*b) (hz : z ≤ 32*b^2) :
    1+8*l+2+x+y+z ≤ 128*b^2 := by
  nlinarith

theorem extra_le : extra p A B l hw ≤ Wire.bill p (A * (l.length+2)^B) l hw := by
  let w := A * (l.length+2)^B
  let b := RAM.width p w (Wire.input l)
  have hw' : 3*l.length+8 ≤ w := hw
  have hwb : w ≤ b := by unfold b RAM.width; omega
  have hsb : slot p w ≤ b := slot_le _ _ _
  have ht := BinaryIO.ticks_cost A B l hw
  rw [BinaryIO.w_eq] at ht
  have hs := BinaryIO.slotTicks_cost p (BinaryIO.ticks A B l).1
    (by rw [← BinaryIO.wordWidth,BinaryIO.w_eq]; omega)
  rw [← BinaryIO.wordWidth,BinaryIO.w_eq] at hs
  have hm : 1 ≤ RAM.units p w (by omega) (Wire.input l) (input_ok w l (by omega)) :=
    le_trans (by decide : 1 ≤ 2) ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  calc
    _ ≤ 128*b^2 := by
      rw [extra,BinaryIO.loadBits_spec]
      exact estimates (by omega) (by omega)
        (ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwb _)))
        (hs.trans (Nat.mul_le_mul_left _ hsb)) (readRun_cost p A B l hw)
    _ ≤ _ := by
      rw [bill_eq]
      exact Nat.le_mul_of_pos_right _ hm

def bill :=
  extra p A B l hw + (BinaryIO.execute p A B l hw).bill p
    (BinaryIO.wordWidth A B l) (BinaryIO.initialized l)

theorem complexity : bill p A B l hw ≤ 2 * Wire.poly p A B l.length := by
  rw [bill,BinaryIO.exec_eq,BinaryIO.w_eq,BinaryIO.init_eq,two_mul]
  have h := polynomial p _ l hw A B le_rfl
  exact Nat.add_le_add ((extra_le p A B l hw).trans h) h

theorem certificate :
    (readRun p A B l hw).1 = BinaryIO.answer p A B l hw ∧
    ((readRun p A B l hw).1 = true ↔ (p.run (A * (l.length+2)^B) (Wire.input l)).num = 1) ∧
    (BinaryIO.execute p A B l hw).root < 2 ^ BinaryIO.slotWidth p A B l ∧
    bill p A B l hw ≤ 2 * Wire.poly p A B l.length := by
  refine ⟨readRun_eq p A B l hw, ?_, ?_, complexity p A B l hw⟩
  · rw [readRun_eq]
    exact BinaryIO.answer_iff p A B l hw
  · rw [BinaryIO.exec_eq,BinaryIO.slot_eq]
    exact (root_range p _ l hw).2

end Bits.Serial

