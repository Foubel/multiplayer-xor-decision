import CycParseFields
import CostParseShape

/-!
The shape check guards all field reads. Numeric validity additionally
requires a modulus at least two and each target strictly below it.
The size n of the alphabet need not be transmitted. Decoding can use
the entire h-bit alphabet without changing the tape.
-/

namespace XG.Cyclic.Parse
open Bits.Wire

def tailLen (l : List Bool) := l.length - start (count l)
def clauses (k : ℕ) (l : List Bool) := tailLen l / stride k (count l)
def modulus (l : List Bool) := read l (count l + 1) (count l)
def targetValue (k : ℕ) (l : List Bool) (e : ℕ) :=
  read l (targetPos k (count l) e) (count l)

def shape (k : ℕ) (l : List Bool) : Prop :=
  0 < count l ∧ 0 < clauses k l ∧ tailLen l % stride k (count l) = 0

def payload (k : ℕ) (l : List Bool) : Prop :=
  1 < modulus l ∧ ∀ e < clauses k l, targetValue k l e < modulus l

def valid (k : ℕ) (l : List Bool) := shape k l ∧ payload k l

instance (k : ℕ) (l : List Bool) : Decidable (shape k l) := by
  unfold shape
  infer_instance

instance (k : ℕ) (l : List Bool) : Decidable (payload k l) := by
  unfold payload
  infer_instance

instance (k : ℕ) (l : List Bool) : Decidable (valid k l) := by
  unfold valid
  infer_instance

variable {k : ℕ}

theorem Game.tail_length (s : Game k) : tailLen s.wire = s.m * stride k s.h := by
  rw [tailLen,s.h_count,s.wire_length,start,Nat.add_sub_cancel_left]
  rfl

theorem Game.clauses_wire (s : Game k) : clauses k s.wire = s.m := by
  rw [clauses,s.tail_length,s.h_count,Nat.mul_div_cancel _ (stride_pos _ s.hh)]

theorem Game.modulus_wire (s : Game k) : modulus s.wire = s.r := by
  rw [modulus,s.h_count,s.read_modulus]

theorem Game.targetValue_wire (s : Game k) (e : Fin s.m) :
    targetValue k s.wire e.val = (s.t e).val := by
  rw [targetValue,s.h_count,s.read_target]

theorem Game.shape_wire (s : Game k) : shape k s.wire := by
  rw [shape,s.clauses_wire,s.tail_length,s.h_count]
  exact ⟨s.hh,s.hm,Nat.mul_mod_left _ _⟩

theorem Game.valid_wire (s : Game k) : valid k s.wire := by
  refine ⟨s.shape_wire,?_⟩
  rw [payload,s.modulus_wire,s.clauses_wire]
  refine ⟨s.hr,?_⟩
  intro e he
  rw [s.targetValue_wire ⟨e,he⟩]
  exact ZMod.val_lt _

variable {l : List Bool}

theorem shape.total (h : shape k l) :
    l.length = start (count l) + clauses k l * stride k (count l) := by
  have he : clauses k l * stride k (count l) = tailLen l :=
    Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr h.2.2)
  have hp := Nat.mul_pos h.2.1 (stride_pos k h.1)
  unfold tailLen at he
  omega

theorem shape.start_le (h : shape k l) : start (count l) ≤ l.length :=
  (Nat.le_add_right _ _).trans_eq h.total.symm

theorem shape.block_end (h : shape k l) {e : ℕ} (he : e < clauses k l) :
    targetPos k (count l) e + stride k (count l) ≤ l.length := by
  rw [h.total,targetPos,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _

theorem shape.target_end (h : shape k l) {e : ℕ} (he : e < clauses k l) :
    targetPos k (count l) e + count l ≤ l.length :=
  target_end_of_block (h.block_end he)

theorem shape.question_end (h : shape k l) {e : ℕ} (he : e < clauses k l)
    (i : Fin k) : questionPos k (count l) e i.val + count l ≤ l.length :=
  question_end_of_block (h.block_end he) i

theorem clauses_le (k : ℕ) (l : List Bool) : clauses k l ≤ l.length :=
  (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

def build (k : ℕ) (l : List Bool) (h : valid k l) : Game k where
  m := clauses k l
  n := 2 ^ count l
  h := count l
  r := modulus l
  hm := h.1.2.1
  hh := h.1.1
  hn := le_rfl
  hr := h.2.1
  hrh := RatPoly.Parse.read_lt _ _ _
  q i e := ⟨read l (questionPos k (count l) e.val i.val) (count l),RatPoly.Parse.read_lt _ _ _⟩
  t e := (targetValue k l e.val : ZMod (modulus l))

theorem build_length (l : List Bool) (h : valid k l) : (build k l h).wire.length = l.length := by
  rw [Game.wire_length]
  exact h.1.total.symm

end XG.Cyclic.Parse

