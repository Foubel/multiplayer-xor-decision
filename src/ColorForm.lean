import ColorK
import Mathlib.Data.Finset.Powerset

/-! Syntax of integral coloured differences. A single mark names exactly
one subgroup. Realisability is checked before any non-commutative
substitution of expressions into groups. -/
namespace XG.Col
noncomputable section
open XG.Aug
variable {W I : Type} [Group W] [DecidableEq I]

structure Mark (N : I → Subgroup W) where
  i : I
  u : W
  mem : u ∈ N i

inductive Form (N : I → Subgroup W) where
  | zero
  | unit (w : W)
  | plus (s t : Form N)
  | neg (s : Form N)
  | push (v : Mark N) (s : Form N)

variable {N : I → Subgroup W}
namespace Form

def lin : Form N → ZR W
  | zero => 0
  | unit w => atom w
  | plus s t => lin s + lin t
  | neg s => - lin s
  | push v s => lin s * diff v.u

def dec (a : I → ℕ) (i j : I) := if i = j then a j - 1 else a j

@[simp] theorem dec_self (a : I → ℕ) (i : I) : dec a i i = a i - 1 := by simp [dec]

/-- At least n factors marked by i in every term. -/
def grade : Form N → I → ℕ → Prop
  | zero, _, _ => True
  | unit _, _, n => n = 0
  | plus s t, i, n => grade s i n ∧ grade t i n
  | neg s, i, n => grade s i n
  | push v s, i, n => grade s i (if v.i = i then n-1 else n)

def enough (N : I → Subgroup W) (a : I → ℕ) (B : Finset I) : Submodule ℤ (ZR W) :=
  AddSubgroup.toIntSubmodule {
    carrier := {z | ∃ e : Form N, lin e = z ∧ ∀ i ∈ B, grade e i (a i)}
    zero_mem' := ⟨zero, rfl, fun _ _ => trivial⟩
    add_mem' := by
      rintro x y ⟨e, rfl,he⟩ ⟨f,rfl,hf⟩
      exact ⟨plus e f,rfl,fun i hi => ⟨he i hi,hf i hi⟩⟩
    neg_mem' := by
      rintro x ⟨e,rfl,he⟩
      exact ⟨neg e,rfl,he⟩ }

theorem realize {a : I → ℕ} {B : Finset I} {z : ZR W} (hz : z ∈ enough N a B) :
    ∃ e : Form N, lin e = z ∧ ∀ i ∈ B, grade e i (a i) := hz

theorem enough_free {a : I → ℕ} {B : Finset I} (h : ∀ i ∈ B, a i = 0) (z : ZR W) :
    z ∈ enough N a B := by
  induction z using atom_induction with
  | zero => exact Submodule.zero_mem _
  | add s t hs ht => exact Submodule.add_mem _ hs ht
  | smul n s hs => exact Submodule.smul_mem _ n hs
  | basis g => exact ⟨unit g, rfl, h⟩

theorem enough_push {a : I → ℕ} {B : Finset I} {z : ZR W} (v : Mark N)
    (hz : z ∈ enough N (dec a v.i) B) :
    z * diff v.u ∈ enough N a B := by
  obtain ⟨e,rfl,he⟩ := realize hz
  exact ⟨push v e,rfl,he⟩

end Form

end
end XG.Col
