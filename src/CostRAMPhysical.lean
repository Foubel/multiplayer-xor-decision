/-
Adapted from Bits/Physical.lean of Deciding perfect four-player XOR
games, Fouad Belhia (2026), Apache License 2.0. See LICENSE and NOTICE.
The slot width now depends on the fixed program and the declared width.
-/
import CostRAMStorage
import CostRAMPolynomial

namespace Bits.Storage
open RAM
open Wire (put read decode decode_put takeBits payload_at payload_length)
variable {w : ℕ} {H : Heap w} {xs : List ℕ}

/-- One fixed multiple of the declared width suffices for the slots.
The coefficient comes from the program syntax alone. -/
def slot (p : P) (w : ℕ) := (rank p + 3) * w
def tape (k : ℕ) (xs : List ℕ) := xs.flatMap (put k)
def peek (k : ℕ) (bits : List Bool) (a : ℕ) := read bits (a*k) k
def readAt (k : ℕ) (bits : List Bool) := fetch (peek k bits)

theorem span_tape (k : ℕ) (h : ∀ x ∈ xs, x < 2 ^ k) : Span (peek k (tape k xs)) 0 xs := by
  intro i hi
  rw [zero_add]
  have he : takeBits (tape k xs) (i*k) k = put k xs[i] := by
    apply List.ext_getElem
    · simp [takeBits]
    intro j _ hj
    have hu : j < k := by simpa using hj
    simp only [takeBits, List.getElem_ofFn, tape, payload_at k i j xs hi hu,
      List.getElem?_eq_getElem hj, Option.getD_some]
  unfold peek Wire.read
  rw [he,decode_put _ _ (h _ (List.getElem_mem _))]

private theorem step_rank (w : ℕ) {a b c d e f : ℕ} (ha : a*w ≤ d) (hb : b*w ≤ e)
    (hc : c*w ≤ f) : stepDegree a b c * w ≤ stepCap w d e f := by
  by_cases hw : w = 0
  · simp [hw]
  have hm := Nat.mul_le_mul_right w (show max a (max b c) ≤ a+b+c by omega)
  rw [Nat.add_mul, Nat.add_mul] at hm
  have hf : f ≤ w*f := Nat.le_mul_of_pos_left f (by omega)
  unfold stepDegree stepCap
  rw [Nat.add_mul, Nat.mul_add]
  omega

theorem rank_le_cap (p : P) (w : ℕ) : rank p * w ≤ cap w p := by
  unfold rank cap
  induction p <;> simp only [RAM.measure] <;> apply step_rank <;>
    first | assumption | simp

theorem slot_le (p : P) (w : ℕ) (x : D) : slot p w ≤ RAM.width p w x := by
  have h := cap_floor p w
  have hr := rank_le_cap p w
  unfold slot RAM.width
  nlinarith

theorem capacity (p : P) {w : ℕ} (hw : 8 ≤ w) :
    2^w + (2*w)^(rank p+2) + 4 < 2^(slot p w) := by
  have h : w ≤ 2^(w-1) := by
    have := Nat.lt_two_pow_self (n := w-1)
    omega
  have h₁ : 2*w ≤ 2^w := by
    calc
      _ ≤ 2 * 2^(w-1) := Nat.mul_le_mul_left 2 h
      _ = 2^(w-1+1) := (pow_succ' _ _).symm
      _ = 2^w := by rw [Nat.sub_add_cancel (by omega)]
  have h₂ := Nat.pow_le_pow_left h₁ (rank p+2)
  have h₃ : 2^w ≤ (2^w)^(rank p+2) := Nat.le_self_pow (by omega) _
  have h₄ : 4 ≤ 2^w := by omega
  have h₅ := Nat.mul_le_mul_right ((2^w)^(rank p+2)) h₄
  rw [slot, Nat.add_mul (rank p+2) 1, one_mul, pow_add 2, Nat.mul_comm (rank p+2),
    pow_mul, Nat.mul_comm _ (2^w)]
  omega

theorem layout_read (p : P) (h : Layout H xs) (hw : 8 ≤ w)
    (hs : H.next ≤ (2*w)^(rank p+2)) (a : ℕ) (ha : a < H.next) :
    readAt (slot p w) (tape (slot p w) xs) a = H.read a :=
  h.matchAt _ (span_tape _ (fun x hx =>
    (h.bounded x hx).trans_lt (lt_of_le_of_lt (by omega) (capacity p hw)))) a ha


def image (p : P) (w : ℕ) (r : Report) := tape (slot p w) (words r.events)
theorem realize (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x)
    (hfit : inputCells x + 2 ≤ w) :
    let r := runRAM p w hw x hx
    let bits := image p w r
    bits.length = r.memory.next * slot p w ∧
    bits.length ≤ (RAM.width p w x)^2 ∧
    (∀ i, i < r.memory.next → readAt (slot p w) bits i = r.memory.read i) ∧
    (readAt (slot p w) bits r.root).value = (p.run w x).num := by
  let r := runRAM p w hw x hx
  let a := execute p w hw x hx
  let bits := image p w r
  have lay := execution p w hw x hx
  have he : bits.length = r.memory.next * slot p w :=
    (payload_length _ _).trans (congrArg (· * slot p w) lay.len)
  have hc := regions p w hw x hx
  have hb : a.heap.next ≤ RAM.width p w x :=
    le_trans (Nat.le_add_right _ _)
      (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) hc)))
  have hs : RAM.width p w x ≤ (2*w)^(rank p+2) :=
    (width_bound p w hw x).trans (Nat.pow_le_pow_left (by omega) _)
  have readback : ∀ i, i < r.memory.next → readAt (slot p w) bits i = r.memory.read i :=
    layout_read p lay hw (hb.trans hs)
  refine ⟨he, he.le.trans ?_, readback, ?_⟩
  · rw [sq]; exact Nat.mul_le_mul hb (slot_le p w x)
  · change (readAt (slot p w) bits r.root).value = _
    rw [readback r.root a.out.range]
    exact runRAM_num p w hw x hx

structure ImageOK (p : P) (w B : ℕ) (r : Report) : Prop where
  length : (image p w r).length = r.memory.next * slot p w
  space : (image p w r).length ≤ B^2
  lookup : ∀ i, i < r.memory.next → readAt (slot p w) (image p w r) i = r.memory.read i
  answer : (readAt (slot p w) (image p w r) r.root).value = r.num

theorem realized (p : P) (w : ℕ) (hw : 8 ≤ w) (x : D) (hx : Small w x)
    (hfit : inputCells x + 2 ≤ w) :
    ImageOK p w (RAM.width p w x) (runRAM p w hw x hx) := by
  have h := realize p w hw x hx hfit
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (runRAM_num p w hw x hx).symm⟩
end Bits.Storage

namespace Bits.Wire
open Storage

variable (p : P) (w : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ w)

def stored := image p w (report p w l hw)
def physical := (readAt (slot p w) (stored p w l hw) (report p w l hw).root).value

theorem physical_spec :
    ImageOK p w (RAM.width p w (input l)) (report p w l hw) :=
  realized p w (by omega) (input l) (input_ok w l (by omega)) (cells_fit w l hw)

theorem physical_eq : physical p w l hw = value p w l hw :=
  (physical_spec p w l hw).answer

theorem physical_bound : (stored p w l hw).length ≤ bill p w l hw := by
  have h := (physical_spec p w l hw).space
  apply h.trans
  rw [bill_eq]
  unfold bitTime RAM.price
  have ht : 1 ≤ RAM.units p w (by omega) (input l) (input_ok w l (by omega)) :=
    le_trans (by decide : 1 ≤ 2) ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)) (Nat.le_mul_of_pos_right _ ht)

theorem storage_polynomial (A B : ℕ) (h : w ≤ A * (l.length+2)^B) :
    (stored p w l hw).length ≤ poly p A B l.length :=
  (physical_bound p w l hw).trans (polynomial p w l hw A B h)

end Bits.Wire

