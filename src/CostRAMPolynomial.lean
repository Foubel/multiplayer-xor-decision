/-
Adapted from Bits/Polynomial.lean and Bits/Decision.lean of Deciding
perfect four-player XOR games, Fouad Belhia (2026), Apache License 2.0.
See LICENSE and NOTICE. The program and width bounds are now arbitrary.
-/
import CostRAMTime
import CostRAMInput

/-!
Generic bound by the syntactic depth of loop bodies. The same program
is used for every input and the charge is read from the actual trace.
-/

namespace Bits.RAM
def depthStep (a b c : ℕ) := max 2 (max a (max b (c+1)))
def depth (p : P) := measure depthStep p

theorem count_bound (w a b c d e f h i j : ℕ)
    (ha : a ≤ 544 * d * (w+1)^h) (hb : b ≤ 544 * e * (w+1)^i)
    (hc : c ≤ 544 * f * (w+1)^j) :
    stepCap w a b c ≤ 544 * countStep d e f * (w+1)^depthStep h i j := by
  let X := (w+1)^depthStep h i j
  have hh : a ≤ 544*d*X := ha.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by unfold depthStep; omega)))
  have hi : b ≤ 544*e*X := hb.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by unfold depthStep; omega)))
  have hj : w*c ≤ 544*f*X := by
    calc
      w*c ≤ (w+1)*(544*f*(w+1)^j) := Nat.mul_le_mul (by omega) hc
      _ = 544*f*(w+1)^(j+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
        (by unfold depthStep; omega))
  have hs : (w+1)^2 ≤ X := Nat.pow_le_pow_right (by omega) (by unfold depthStep; omega)
  change 512*(w+1)^2 + a + b + w*(c+32) ≤ 544 * (1+d+e+f) * X
  nlinarith [show w ≤ (w+1)^2 by nlinarith]

theorem cap_depth (w : ℕ) (p : P) : cap w p ≤ 544 * nodes p * (w+1)^depth p := by
  unfold cap nodes depth
  induction p <;> simp only [measure] <;> apply count_bound <;>
    first | assumption | exact Nat.zero_le _

end Bits.RAM

namespace Bits.Wire

theorem cells (l : List Bool) : inputCells (input l) = 3*l.length+2 := by
  simp only [input,encL,inputCells]
  suffices h : listCells (l.map bit) = 3*l.length by omega
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,listCells,bit,inputCells,List.length_cons] at *; omega
theorem input_ok (w : ℕ) (l : List Bool) (hw : 8 ≤ w) : Small w (input l) := by
  simp only [input, encL, Small]
  intro x hx
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  cases a <;> simp only [bit, Small] <;> apply small <;> simp
  omega

theorem cells_fit (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    inputCells (input l) + 2 ≤ w := by
  rw [cells]
  omega

def report (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) : Report :=
  runRAM p w (by omega) (input l) (input_ok w l (by omega))

def value (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) : ℕ :=
  (report p w l hw).num

def bill (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) : ℕ :=
  (report p w l hw).bill p w (input l)

theorem report_num (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    (report p w l hw).num = (p.run w (input l)).num :=
  runRAM_num p _ _ _ _

theorem value_eq (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    value p w l hw = (p.run w (input l)).num :=
  report_num p w l hw

theorem bill_eq (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    bill p w l hw = bitTime p w (by omega) (input l) (input_ok w l (by omega)) :=
  runRAM_bill p _ _ _ _

def power (p : P) := max 4 (RAM.depth p)
def factor (p : P) := 160002 + 2176 * RAM.nodes p
def bound (p : P) (w : ℕ) := factor p * (w+1)^power p

theorem gen_bound (w : ℕ) : RAM.generation w ≤ 160000*(w+1)^4 := by
  have h : RAM.library w ≤ 400*(w+1)^2 := by
    unfold RAM.library RAM.slots; nlinarith
  calc
    _ ≤ (400*(w+1)^2)^2 := (RAM.generation_le w).trans (Nat.pow_le_pow_left h _)
    _ = _ := by rw [mul_pow,← pow_mul]; rfl

theorem cap_program (p : P) (w : ℕ) : RAM.cap w p ≤ 544*RAM.nodes p*(w+1)^power p :=
  (RAM.cap_depth w p).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

theorem width_power (p : P) (w : ℕ) : w+1 ≤ (w+1)^power p :=
  Nat.le_self_pow (by unfold power; omega) _

theorem footprint (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    RAM.width p w (input l) ≤ bound p w := by
  have h := cap_program p w
  have h₁ := cells_fit w l hw
  have h₂ := width_power p w
  unfold RAM.width bound factor
  rw [Nat.add_mul, Nat.mul_assoc 2176]
  rw [Nat.mul_assoc 544] at h
  omega

theorem transactions (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    RAM.units p w (by omega) (input l) (input_ok w l (by omega)) ≤ bound p w := by
  have h := cap_program p w
  have h₁ := cells_fit w l hw
  have h₂ := width_power p w
  have h₃ : RAM.generation w ≤ 160000*(w+1)^power p :=
    (gen_bound w).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have h₄ := (RAM.execute p w (by omega) (input l) (input_ok w l (by omega))).bound
  have hn := RAM.nodes_le (show 8 ≤ w by omega) p
  unfold RAM.units bound factor
  rw [Nat.add_mul, Nat.mul_assoc 2176]
  rw [Nat.mul_assoc 544] at h
  omega

/-- The opcodes and loop nesting are fixed. The two remaining parameters
bound the width as a monomial in the padded length. -/
def poly (p : P) (A B n : ℕ) :=
  128 * factor p ^ 3 * (A+1)^(power p * 3) * (n+2)^(B * (power p * 3))

theorem bound_cube (p : P) (w n A B : ℕ) (h : w ≤ A * (n+2)^B) :
    128 * bound p w ^ 3 ≤ poly p A B n := by
  have hw : w+1 ≤ (A+1) * (n+2)^B := by
    have hp : 0 < (n+2)^B := Nat.pow_pos (by omega)
    rw [Nat.add_mul, one_mul]
    omega
  calc
    _ = 128 * factor p ^ 3 * (w+1)^(power p*3) := by
      unfold bound
      rw [mul_pow, ← pow_mul, mul_assoc]
    _ ≤ 128 * factor p ^ 3 * ((A+1) * (n+2)^B)^(power p*3) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = _ := by unfold poly; rw [mul_pow, ← pow_mul, ← mul_assoc]

theorem bill_bound (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w) :
    bill p w l hw ≤ 128 * bound p w ^ 3 := by
  rw [bill_eq]
  calc
    _ ≤ 128 * bound p w ^ 2 * bound p w :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (footprint p w l hw) _))
        (transactions p w l hw)
    _ = _ := by ring

theorem polynomial (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w)
    (A B : ℕ) (h : w ≤ A * (l.length+2)^B) :
    bill p w l hw ≤ poly p A B l.length :=
  (bill_bound p w l hw).trans (bound_cube p w l.length A B h)

theorem report_spec (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w)
    (A B : ℕ) (h : w ≤ A * (l.length+2)^B) :
    let r := report p w l hw
    r.root < r.memory.next ∧
    r.events.foldl RAM.Event.apply (RAM.start w).raw = r.memory ∧
    2 + (r.events.map RAM.Event.cells).sum = r.memory.next ∧
    RAM.denote r.memory.read r.memory.next r.root = p.run w (input l) ∧
    r.num = (p.run w (input l)).num ∧
    r.bill p w (input l) ≤ poly p A B l.length := by
  obtain ⟨hr,he,hc,hd,hn,_⟩ :=
    runRAM_spec p w (by omega) (input l) (input_ok w l (by omega))
  exact ⟨hr,he,hc,hd,hn,polynomial p w l hw A B h⟩

end Bits.Wire

