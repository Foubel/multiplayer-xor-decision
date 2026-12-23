import CostRAMInput
import CostBuildDef

/- One target bit followed by k unsigned binary labels per clause.
   The width of each label is stored once in the unary header. -/
namespace XG.RatPoly.Parse
open Bits Bits.Wire

structure Game (k : ℕ) where
  m : ℕ
  n : ℕ
  h : ℕ
  hm : 0 < m
  hh : 0 < h
  hn : n ≤ 2^h
  q : Table k m n
  t : Targets m

variable {k : ℕ}

namespace Game

def questions (s : Game k) (e : Fin s.m) : List ℕ :=
  List.ofFn fun i : Fin k => (s.q i e).val

def block (s : Game k) (e : Fin s.m) : List Bool :=
  decide ((s.t e).val = 1) :: (s.questions e).flatMap (put s.h)

def wire (s : Game k) : List Bool :=
  header s.h ++ (List.ofFn s.block).flatten

@[simp] theorem questions_length (s : Game k) (e : Fin s.m) :
    (s.questions e).length = k := List.length_ofFn

@[simp] theorem block_length (s : Game k) (e : Fin s.m) :
    (s.block e).length = 1 + k * s.h := by
  rw [block, List.length_cons, payload_length, questions_length, Nat.add_comm]

theorem wire_length (s : Game k) :
    s.wire.length = s.h + 1 + s.m * (1 + k * s.h) := by
  rw [wire, List.length_append, List.length_flatten, List.map_ofFn]
  simp only [Function.comp_def, block_length, List.ofFn_const, List.sum_replicate,
    smul_eq_mul, header, List.length_append, List.length_replicate, List.length_singleton]

theorem m_le (s : Game k) : s.m ≤ s.wire.length := by
  rw [wire_length]
  exact (Nat.le_mul_of_pos_right _ (by omega : 0 < 1 + k * s.h)).trans (Nat.le_add_left _ _)

theorem h_le (s : Game k) : s.h ≤ s.wire.length := by rw [wire_length]; omega

theorem h_count (s : Game k) : count s.wire = s.h := by
  rw [count, wire, counted_header]

end Game

def env (k : ℕ) (w : ℕ → ℕ) (hw : ∀ l, k + 3*l + 8 ≤ w l) : Env (Game k) where
  w s := w s.wire.length
  mem s := input s.wire
  ok _ := (Nat.le_add_left _ _).trans (hw _)

abbrev Solve (k : ℕ) (w : ℕ → ℕ) (hw : ∀ l, k + 3*l + 8 ≤ w l) (f : Game k → Bool) :=
  C (env k w hw) (fun s => D.n s.m) →
  C (env k w hw) (fun s => Build.encQ s.q) →
  C (env k w hw) (fun s => encV s.t) →
  C (env k w hw) (fun s => D.n (f s).toNat)

end XG.RatPoly.Parse
