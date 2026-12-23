import BareRefine
import CostCanonical
import CostFast

/-! A bit-to-bit algorithm working on physical addresses. The exposed
code and tariff depend only on the finite program and the input bits. -/
namespace Bits.Bare

open Storage
variable (p : P) (A B : ℕ) (l : List Bool)

def report := run p (BinaryIO.wordWidth A B l) l

def scan : Bool × ℕ :=
  let r := report p A B l
  let k := BinaryIO.slotWidth p A B l
  Serial.reply k r.root (tape k (words r.events))

def answer : Bool := (scan p A B l).1

def cost : ℕ :=
  let r := report p A B l
  let w := BinaryIO.wordWidth A B l
  let b := w + (3*l.length+2) + 4 * RAM.cap w p + 2
  let init := 1 + 8*l.length + 2 + (BinaryIO.ticks A B l).2 +
    (BinaryIO.slotTicks p (BinaryIO.ticks A B l).1).2
  init + (scan p A B l).2 + RAM.price b *
    (2 + RAM.nodes p + RAM.generation w + (r.events.map (RAM.Event.units w)).sum)

variable (hw : 3*l.length+8 ≤ A*(l.length+2)^B)

include hw in
theorem report_eq : report p A B l = BinaryIO.execute p A B l hw := by
  rw [report,BinaryIO.exec_eq,BinaryIO.w_eq,run_eq _ _ _ hw]
  rfl

include hw in
theorem scan_eq : scan p A B l = Serial.readRun p A B l hw := by
  rw [scan,report_eq _ _ _ _ hw]; rfl

include hw in
theorem answer_eq : answer p A B l = BinaryIO.answer p A B l hw := by
  rw [answer,scan_eq _ _ _ _ hw,Serial.readRun_eq]

include hw in
theorem cost_eq : cost p A B l = Serial.bill p A B l hw := by
  simp only [cost,Serial.bill,Serial.extra,Report.bill,RAM.width,
    report_eq _ _ _ _ hw,scan_eq _ _ _ _ hw,BinaryIO.loadBits_spec,
    BinaryIO.init_eq,Wire.cells]

include hw in
theorem correctness :
    (answer p A B l = true ↔ (p.run (A*(l.length+2)^B) (Wire.input l)).num = 1) ∧
    cost p A B l ≤ 2 * Wire.poly p A B l.length := by
  rw [answer_eq _ _ _ _ hw,cost_eq _ _ _ _ hw]
  exact ⟨BinaryIO.answer_iff _ _ _ _ hw, Serial.complexity _ _ _ _ hw⟩

theorem events (w : ℕ) (h : 3*l.length+8 ≤ w) :
    (run p w l).events.length ≤ ((run p w l).events.map (RAM.Event.units w)).sum := by
  rw [run_eq p w l h]
  exact RAM.events_le_work _ _ _ _ _

#print axioms correctness
end Bits.Bare

