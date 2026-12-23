import CycDef
import CostRAMInput
import CostBuildDef

/-!
A unary width header, then the modulus, then all clauses. The modulus,
the target and each question occupy h bits, most significant bit first.
The number of fields and the tape length are exact.
-/

namespace XG.Cyclic.Parse
open Bits Bits.Wire

structure Game (k : ℕ) where
  m : ℕ
  n : ℕ
  h : ℕ
  r : ℕ
  hm : 0 < m
  hh : 0 < h
  hn : n ≤ 2^h
  hr : 1 < r
  hrh : r < 2^h
  q : Table k m n
  t : Targets m r

variable {k : ℕ}

namespace Game

instance (s : Game k) : NeZero s.r := ⟨(Nat.zero_lt_of_lt s.hr).ne'⟩

def questions (s : Game k) (e : Fin s.m) : List ℕ :=
  List.ofFn fun i : Fin k => (s.q i e).val

def block (s : Game k) (e : Fin s.m) : List Bool :=
  put s.h (s.t e).val ++ (s.questions e).flatMap (put s.h)

def wire (s : Game k) : List Bool :=
  header s.h ++ (put s.h s.r ++ (List.ofFn s.block).flatten)

@[simp] theorem questions_length (s : Game k) (e : Fin s.m) :
    (s.questions e).length = k := List.length_ofFn

@[simp] theorem block_length (s : Game k) (e : Fin s.m) :
    (s.block e).length = (k+1) * s.h := by
  rw [block,List.length_append,put_length,payload_length,questions_length,Nat.succ_mul,Nat.add_comm]

theorem wire_length (s : Game k) :
    s.wire.length = s.h + 1 + s.h + s.m * ((k+1) * s.h) := by
  rw [wire,List.length_append,List.length_append,put_length,← add_assoc,List.length_flatten,
    List.map_ofFn]
  simp only [Function.comp_def,block_length,List.ofFn_const,List.sum_replicate,
    smul_eq_mul,header,List.length_append,List.length_replicate,List.length_singleton]

theorem m_le (s : Game k) : s.m ≤ s.wire.length := by
  rw [wire_length]
  exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos k) s.hh)).trans
    (Nat.le_add_left _ _)

theorem h_le (s : Game k) : s.h ≤ s.wire.length := by rw [wire_length]; omega

theorem h_count (s : Game k) : count s.wire = s.h := by
  rw [count,wire,counted_header]

end Game

def env (k : ℕ) (w : ℕ → ℕ) (hw : ∀ l, k + 3*l + 8 ≤ w l) : Env (Game k) where
  w s := w s.wire.length
  mem s := input s.wire
  ok _ := (Nat.le_add_left _ _).trans (hw _)

abbrev Solve (k : ℕ) (w : ℕ → ℕ) (hw : ∀ l, k + 3*l + 8 ≤ w l) (f : Game k → Bool) :=
  C (env k w hw) (fun s => D.n s.m) →
  C (env k w hw) (fun s => D.n s.r) →
  C (env k w hw) (fun s => D.n s.h) →
  C (env k w hw) (fun s => RatPoly.Build.encQ s.q) →
  C (env k w hw) (fun s => encV s.t) →
  C (env k w hw) (fun s => D.n (f s).toNat)

end XG.Cyclic.Parse

