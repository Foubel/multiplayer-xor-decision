/-
Adapted from Bits/BinaryIO.lean of Deciding perfect four-player XOR
games, Fouad Belhia (2026), Apache License 2.0. See LICENSE and NOTICE.
Both program and width polynomial are parameters of the machine.
-/
import CostRAMUnary
import CostRAMFiniteWires

/-!
A finite bit array is the sole variable input. Widths are produced in
unary and the reply is read from the two slots starting at the root.
-/

namespace Bits.BinaryIO
open Wire Storage

variable (p : P) (A B : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ A * (l.length+2)^B)

def execute :=
  runRAM p (wordWidth A B l) (by rw [w_eq]; omega) (initialized l)
    (by rw [init_eq,w_eq]; exact input_ok _ _ (by omega))

theorem exec_eq : execute p A B l hw = report p (A * (l.length+2)^B) l hw := by
  simp only [execute,w_eq,init_eq,report]

/-- At most two physical slots are read. Only a tag 1 followed by the
payload 1 + 4 encodes acceptance. -/
def readReply (p : ℕ → ℕ) (i : ℕ) : Bool := decide (p i = 1 ∧ p (i+1) = 5)
theorem reply (p : ℕ → ℕ) (i : ℕ) :
    readReply p i = true ↔ (fetch p i).value = 1 := by
  simp only [readReply,decide_eq_true_eq,fetch]
  split_ifs <;> simp only [RAM.Cell.value] <;> omega

def answer : Bool :=
  let r := execute p A B l hw
  let k := slotWidth p A B l
  readReply (peek k (tape k (words r.events))) r.root

theorem answer_iff : answer p A B l hw = true ↔
    (p.run (A * (l.length+2)^B) (Wire.input l)).num = 1 := by
  simp only [answer,exec_eq,slot_eq,reply]
  exact Iff.of_eq (congrArg (· = 1) ((physical_eq p _ l hw).trans (value_eq p _ l hw)))

theorem answer_eq (a : Bool)
    (ha : (p.run (A * (l.length+2)^B) (Wire.input l)).num = a.toNat) :
    answer p A B l hw = a := by
  have h := answer_iff p A B l hw
  rw [ha] at h
  cases a <;> simpa using h

/-- Input copy, padding, generation of the two unary widths, and a
quadratic allowance for the final address arithmetic and output test. -/
def extra :=
  (loadBits l).2 + 2 + (ticks A B l).2 + (slotTicks p (ticks A B l).1).2 +
    2*(slotWidth p A B l + 1)^2

theorem extra_le : extra p A B l ≤ Wire.bill p (A * (l.length+2)^B) l hw := by
  let w := A * (l.length+2)^B
  let b := RAM.width p w (Wire.input l)
  have hw' : 3*l.length+8 ≤ w := hw
  have hwb : w ≤ b := by unfold b RAM.width; omega
  have hsb : slot p w ≤ b := slot_le _ _ _
  have ht := ticks_cost A B l hw
  rw [w_eq] at ht
  have hs := slotTicks_cost p (ticks A B l).1 (by rw [← wordWidth,w_eq]; omega)
  rw [← wordWidth,w_eq] at hs
  have hm : 1 ≤ RAM.units p w (by omega) (Wire.input l) (input_ok w l (by omega)) :=
    le_trans (by decide : 1 ≤ 2) ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  calc
    _ ≤ 1 + 8*b + 2 + 15*b^2 + 16*b + 2*(b+1)^2 := by
      rw [extra,loadBits_spec,slot_eq]
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
      · simp only
        omega
      · exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwb _))
      · exact hs.trans (Nat.mul_le_mul_left _ hsb)
      · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hsb) _)
    _ ≤ 128*b^2 := by nlinarith
    _ ≤ _ := by
      rw [bill_eq]
      exact Nat.le_mul_of_pos_right _ hm

def bill :=
  extra p A B l + (execute p A B l hw).bill p (wordWidth A B l) (initialized l)

theorem bill_le : bill p A B l hw ≤ 2 * Wire.bill p (A * (l.length+2)^B) l hw := by
  rw [bill, exec_eq, w_eq, init_eq, two_mul]
  exact Nat.add_le_add_right (extra_le p A B l hw) _

theorem complexity : bill p A B l hw ≤ 2 * Wire.poly p A B l.length :=
  (bill_le p A B l hw).trans (Nat.mul_le_mul_left 2 (polynomial p _ l hw A B le_rfl))

theorem storage :
    (tape (slotWidth p A B l) (words (execute p A B l hw).events)).length ≤
      bill p A B l hw := by
  rw [bill,exec_eq,w_eq,init_eq,slot_eq]
  exact (physical_bound p _ l hw).trans (Nat.le_add_left _ _)

/-- The root reply, serialized storage and full charge are for the same
program and input, with no validity predicate on the bit string. -/
theorem certificate :
    let r := execute p A B l hw
    let w := A * (l.length+2)^B
    let x := Wire.input l
    r.root < r.memory.next ∧
    r.events.foldl RAM.Event.apply (RAM.start w).raw = r.memory ∧
    2 + (r.events.map RAM.Event.cells).sum = r.memory.next ∧
    RAM.denote r.memory.read r.memory.next r.root = p.run w x ∧
    ImageOK p w (RAM.width p w x) r ∧
    (answer p A B l hw = true ↔ (p.run w x).num = 1) ∧
    (tape (slotWidth p A B l) (words r.events)).length ≤ bill p A B l hw ∧
    bill p A B l hw ≤ 2 * Wire.poly p A B l.length := by
  refine ⟨?_, ?_, ?_, ?_, ?_, answer_iff p A B l hw, storage p A B l hw,
    complexity p A B l hw⟩
  all_goals rw [exec_eq]
  · exact (report_spec p _ l hw A B le_rfl).1
  · exact (report_spec p _ l hw A B le_rfl).2.1
  · exact (report_spec p _ l hw A B le_rfl).2.2.1
  · exact (report_spec p _ l hw A B le_rfl).2.2.2.1
  · exact physical_spec p _ l hw

end Bits.BinaryIO

