/-
Adapted from Bits/BinaryIO.lean of Deciding perfect four-player XOR
games, Fouad Belhia (2026), Apache License 2.0. See LICENSE and NOTICE.
The unary width generator now covers arbitrary fixed A and B.
-/
import CostRAMPhysical

namespace Bits.BinaryIO
open Wire Storage

/-- Streaming copy: a pair consists of the output and the number of
bit moves, including a fixed allowance for advancing the two heads. -/
def loadBits : List Bool → List D × ℕ
  | [] => ([],1)
  | b::l => let (d,c) := loadBits l; (bit b :: d, c+8)

theorem loadBits_spec (l : List Bool) :
    loadBits l = (l.map bit,1+8*l.length) := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp only [loadBits,ih,List.map_cons,List.length_cons]; congr 1

def inner : List Bool → List Bool × ℕ
  | [] => ([],2)
  | _::s => let (a,t) := inner s; (true :: a, t+4)

def outer (s : List Bool) : List Bool → List Bool × ℕ
  | [] => ([],2)
  | _::l =>
    let (a,t) := inner s
    let (b,u) := outer s l
    (a++b,t+u+4+s.length)

theorem inner_spec (l : List Bool) :
    inner l = (List.replicate l.length true, 2+4*l.length) := by
  induction l with
  | nil => rfl
  | cons _ l ih =>
    simp only [inner, ih, List.length_cons, List.replicate_succ]
    congr 1

theorem outer_spec (s l : List Bool) :
    outer s l =
      (List.replicate (l.length*s.length) true, 2+l.length*(6+5*s.length)) := by
  induction l with
  | nil => simp [outer]
  | cons x l ih =>
    simp only [outer, ih, inner_spec, List.length_cons, Nat.succ_mul,
      Nat.add_comm (l.length * s.length), List.replicate_add]
    congr 1
    omega

/-- Write a fixed block one bit at a time. -/
def seed : ℕ → List Bool × ℕ
  | 0 => ([],2)
  | j+1 => let (d,c) := seed j; (true :: d, c+4)

theorem seed_spec (j : ℕ) :
    seed j = (List.replicate j true, 2+4*j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [seed, ih, List.replicate_succ]
    congr 1

/-- Start with A markers and multiply the number of markers by the
length of s at each of the B stages. The arithmetic expression for the
length serves only in the proof. -/
def scans (A : ℕ) (s : List Bool) : ℕ → List Bool × ℕ
  | 0 => seed A
  | B+1 =>
    let (a,t) := scans A s B
    let (b,u) := outer a s
    (b, t+u+2)

theorem scans_exact (A B : ℕ) (s : List Bool) :
    (scans A s B).1 = List.replicate (A*s.length^B) true := by
  induction B with
  | zero => simp [scans,seed_spec]
  | succ B ih =>
    simp only [scans, outer_spec, ih, List.length_replicate]
    congr 1
    ring

theorem scans_cost (A B : ℕ) (s : List Bool) (ha : 0 < A) (hs : 0 < s.length) :
    (scans A s B).2 ≤ (B+1) * (15*(A*s.length^B)) := by
  induction B with
  | zero =>
    simp only [scans,seed_spec,pow_zero,mul_one]
    omega
  | succ B ih =>
    have hpow : 0 < A * s.length^B := Nat.mul_pos ha (Nat.pow_pos hs)
    have hlen : A*s.length^(B+1) = s.length * (A*s.length^B) := by ring
    have hm : A*s.length^B ≤ A*s.length^(B+1) := by
      rw [hlen]
      exact Nat.le_mul_of_pos_left _ hs
    have hc : s.length ≤ A*s.length^(B+1) := by
      rw [hlen]
      exact Nat.le_mul_of_pos_right _ hpow
    have h := ih.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 15 hm))
    simp only [scans, outer_spec, scans_exact, List.length_replicate]
    rw [Nat.add_mul (B+1) 1, one_mul, Nat.mul_add s.length 6,
      Nat.mul_left_comm s.length 5, ← hlen]
    omega

def ticks (A B : ℕ) (l : List Bool) := scans A (false::false::l) B

theorem ticks_spec (A B : ℕ) (l : List Bool) :
    (ticks A B l).1 = List.replicate (A * (l.length+2)^B) true :=
  scans_exact _ _ _

def initialized (l : List Bool) := D.a (loadBits l).1
def wordWidth (A B : ℕ) (l : List Bool) := (ticks A B l).1.length

theorem init_eq (l : List Bool) : initialized l = Wire.input l := by
  rw [initialized,loadBits_spec]
  rfl

theorem w_eq (A B : ℕ) (l : List Bool) : wordWidth A B l = A * (l.length+2)^B := by
  rw [wordWidth,ticks_spec,List.length_replicate]

theorem ticks_cost (A B : ℕ) (l : List Bool) (hw : 3*l.length+8 ≤ A * (l.length+2)^B) :
    (ticks A B l).2 ≤ 15 * (wordWidth A B l)^2 := by
  have ha : 0 < A := by
    by_contra! h
    rw [show A = 0 by omega, zero_mul] at hw
    omega
  have hb : B+1 ≤ A * (l.length+2)^B := by
    calc
      _ ≤ 2^B := Nat.lt_two_pow_self
      _ ≤ (l.length+2)^B := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.le_mul_of_pos_left _ ha
  rw [w_eq]
  calc
    _ ≤ (B+1) * (15*(A*(l.length+2)^B)) := scans_cost A B (false::false::l) ha (by simp)
    _ ≤ (A*(l.length+2)^B) * (15*(A*(l.length+2)^B)) := Nat.mul_le_mul_right _ hb
    _ = _ := by ring

/-- A fixed number of scans of the unary width produces the slot width
used for the tape representation of the heap. -/
def slotTicks (p : P) (u : List Bool) : List Bool × ℕ :=
  let (s,c) := seed (RAM.rank p + 3)
  let (t,d) := outer u s
  (t,c+d)

theorem slotTicks_spec (p : P) (u : List Bool) :
    (slotTicks p u).1 = List.replicate (slot p u.length) true := by
  simp only [slotTicks, seed_spec, outer_spec, List.length_replicate, slot]

theorem slotTicks_cost (p : P) (u : List Bool) (hu : 8 ≤ u.length) :
    (slotTicks p u).2 ≤ 16 * slot p u.length := by
  simp only [slotTicks, seed_spec, outer_spec, List.length_replicate, slot]
  nlinarith [Nat.mul_le_mul_left (RAM.rank p+3) hu]

def slotWidth (p : P) (A B : ℕ) (l : List Bool) :=
  (slotTicks p (ticks A B l).1).1.length

theorem slot_eq (p : P) (A B : ℕ) (l : List Bool) :
    slotWidth p A B l = slot p (A * (l.length+2)^B) := by
  rw [slotWidth, slotTicks_spec, List.length_replicate, ← wordWidth, w_eq]

end Bits.BinaryIO

