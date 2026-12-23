import CostParseDef
import CostKernel

/-! A polynomial word/loop bound that suffices simultaneously for
parsing, Gram construction, all integer parameters and elimination.
Only k and s are fixed when the program is generated. -/
namespace XG.RatPoly.Compile
open Bits
variable {k m s l : ℕ}

def factor (k s : ℕ) := Build.cap k s + 18 * (bits k s + 1) + k + 32

def power (k s : ℕ) := colDepth k s * 2

def width (k s l : ℕ) := factor k s * (l+2)^power k s

theorem depth_pos (k s : ℕ) : 0 < colDepth k s := Nat.succ_pos _

theorem width_ok (k s l : ℕ) : k + 3*l + 8 ≤ width k s l := by
  have h : l+2 ≤ (l+2)^power k s :=
    Nat.le_self_pow (by unfold power; have := depth_pos k s; omega) _
  have f : k+32 ≤ factor k s := by unfold factor; omega
  exact le_trans (b := (k+32)*(l+2)) (by nlinarith) (Nat.mul_le_mul f h)

theorem width_cap (k s l : ℕ) : Build.cap k s ≤ width k s l := by
  exact le_trans (b := factor k s) (by unfold factor; omega)
    (Nat.le_mul_of_pos_right _ (by positivity))

theorem length_budget (k m s : ℕ) :
    (m+1)^colDepth k s + 2 ≤ budget k m s := by
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem budget_upper (k s : ℕ) (hl : m ≤ l) :
    budget k m s ≤ 9 * (bits k s + 1) * (l+2)^power k s := by
  have h : (m+1)^colDepth k s + 2 ≤ 3 * (l+2)^colDepth k s := by
    have := Nat.pow_le_pow_left (show m+1 ≤ l+2 by omega) (colDepth k s)
    have : 0 < (l+2)^colDepth k s := by positivity
    omega
  calc
    _ ≤ (3*(l+2)^colDepth k s)^2 * (bits k s + 1) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = _ := by rw [power, pow_mul]; ring

theorem width_budget (k s : ℕ) (hl : m ≤ l) :
    2 * budget k m s + 4 ≤ width k s l := by
  have h := budget_upper k s hl
  have ht : 0 < (l+2)^power k s := by positivity
  have he : (2*(9*(bits k s+1)) + 4) * (l+2)^power k s ≤ width k s l :=
    Nat.mul_le_mul_right _ (by unfold factor; omega)
  rw [Nat.add_mul, Nat.mul_assoc 2] at he
  omega

theorem width_cols (k s : ℕ) (hl : m ≤ l) :
    2 * (cols k m s).length ≤ width k s l := by
  have := width_budget k s hl
  have := length_cols k m s
  have := length_budget k m s
  omega

theorem width_size (k s : ℕ) (hl : m ≤ l) :
    (m+1)^colDepth k s ≤ width k s l := by
  have := width_budget k s hl
  have := length_budget k m s
  omega

variable {ι : Type} {g : Env ι} {x y : ι → ℕ}

def fixed (c : ℕ) (hc : ∀ i, c ≤ g.w i) : C g (fun _ => D.n c) :=
  match c with
  | 0 => C.zero g
  | a+1 => (fixed a (fun i => (Nat.le_succ a).trans (hc i))).nadd (C.one g) hc

def times (cx : C g (fun i => D.n (x i))) (cy : C g (fun i => D.n (y i)))
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (h : ∀ i, x i * y i ≤ g.w i) :
    C g (fun i => D.n (x i*y i)) :=
  C.bin .mul cx cy
    (fun i => small ((Nat.le_mul_of_pos_right _ (hy i)).trans (h i)))
    (fun i => small ((Nat.le_mul_of_pos_left _ (hx i)).trans (h i)))
    (fun i => small (h i))

def exponent (cx : C g (fun i => D.n (x i))) (hx : ∀ i, 0 < x i) (d : ℕ)
    (h : ∀ i, x i ^ d ≤ g.w i) : C g (fun i => D.n (x i^d)) :=
  match d with
  | 0 => (C.one g).congr (by intro i; rw [pow_zero])
  | a+1 =>
    let ca := exponent cx hx a (fun i =>
      (Nat.pow_le_pow_right (hx i) (Nat.le_succ a)).trans (h i))
    (times ca cx (fun i => pow_pos (hx i) _) hx (fun i => by rw [← pow_succ]; exact h i)).congr
      (by intro i; rw [pow_succ])

def budget_code (k s : ℕ) (M : ι → ℕ) (cm : C g (fun i => D.n (M i)))
    (h : ∀ i, budget k (M i) s ≤ g.w i) :
    C g (fun i => D.n (budget k (M i) s)) := by
  have ha (i : ι) := (length_budget k (M i) s).trans (h i)
  have hc (i : ι) : M i+1 ≤ g.w i := by
    have := Nat.le_self_pow (depth_pos k s).ne' (M i+1)
    have := ha i
    omega
  let c := exponent (cm.nadd (C.one g) hc) (fun _ => Nat.succ_pos _) (colDepth k s)
    (fun i => (Nat.le_add_right _ _).trans (ha i))
  let two := fixed 2 (fun i => le_trans (by decide : 2 ≤ 8) (g.ok i))
  let d := c.nadd two ha
  have hs (i : ι) : ((M i+1)^colDepth k s+2)^2 ≤ g.w i :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos (bits k s))).trans (h i)
  let a := exponent d (fun _ => Nat.succ_pos _) 2 hs
  let b := fixed (g := g) (bits k s + 1) (fun i => (bits_lt_budget k (M i) s).trans_le (h i))
  exact times a b (fun _ => by positivity) (fun _ => Nat.succ_pos _) h

end XG.RatPoly.Compile
