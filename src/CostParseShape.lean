/-
The header and put_decode lemmas are adapted from Bits/CheckInput.lean
of Deciding perfect four-player XOR games, Fouad Belhia (2026), Apache
License 2.0. See LICENSE and NOTICE. The block format is new.
-/
import CostParseFields

namespace XG.RatPoly.Parse
open Bits.Wire

def tailLen (l : List Bool) := l.length - (count l + 1)
def clauses (k : ℕ) (l : List Bool) := tailLen l / stride k (count l)

def valid (k : ℕ) (l : List Bool) : Prop :=
  0 < count l ∧ 0 < clauses k l ∧ tailLen l % stride k (count l) = 0

instance (k : ℕ) (l : List Bool) : Decidable (valid k l) := by
  unfold valid
  infer_instance

variable {k : ℕ}

theorem Game.tail_length (s : Game k) : tailLen s.wire = s.m * stride k s.h := by
  rw [tailLen, s.h_count, s.wire_length, Nat.add_sub_cancel_left]
  rfl

theorem Game.clauses_wire (s : Game k) : clauses k s.wire = s.m := by
  rw [clauses, s.tail_length, s.h_count, Nat.mul_div_cancel _ (stride_pos _ _)]

theorem Game.valid_wire (s : Game k) : valid k s.wire := by
  rw [valid, s.clauses_wire, s.tail_length, s.h_count]
  exact ⟨s.hh, s.hm, Nat.mul_mod_left _ _⟩

theorem valid.total {l : List Bool} (h : valid k l) :
    l.length = count l + 1 + clauses k l * stride k (count l) := by
  have he : clauses k l * stride k (count l) = tailLen l :=
    Nat.div_mul_cancel (Nat.dvd_iff_mod_eq_zero.mpr h.2.2)
  have hp := Nat.mul_pos h.2.1 (stride_pos k (count l))
  unfold tailLen at he
  omega

theorem put_decode (l : List Bool) : put l.length (decode l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l y ih =>
    have hd : decode (l ++ [y]) = feed (decode l) y := by simp [decode]
    rw [List.length_append, List.length_singleton, hd, put]
    have h₁ : feed (decode l) y / 2 = decode l := by cases y <;> simp [feed] <;> omega
    have h₂ : decide (feed (decode l) y % 2 = 1) = y := by
      cases y with
      | false => apply decide_eq_false_iff_not.mpr; change ¬ (decode l + decode l + 0) % 2 = 1; omega
      | true => apply decide_eq_true_iff.mpr; change (decode l + decode l + 1) % 2 = 1; omega
    rw [h₁, h₂, ih]

private theorem header_cases (l : List Bool) :
    (∃ h, l = List.replicate h true) ∨ ∃ h v, l = header h ++ v := by
  induction l with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons x l ih =>
    cases x with
    | false => exact Or.inr ⟨0, l, rfl⟩
    | true =>
      rcases ih with ⟨h, rfl⟩ | ⟨h, v, rfl⟩
      · exact Or.inl ⟨h+1, by rw [List.replicate_succ]⟩
      · exact Or.inr ⟨h+1, v, by simp [header, List.replicate_succ]⟩

private theorem count_replicate (h : ℕ) : count (List.replicate h true) = h := by
  suffices hh : (List.replicate h true).foldl countStep (0, true) = (h, true) by
    rw [count, hh]
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    rfl

theorem has_header (l : List Bool) (hl : count l < l.length) : ∃ v, l = header (count l) ++ v := by
  rcases header_cases l with ⟨h, rfl⟩ | ⟨h, v, rfl⟩
  · rw [count_replicate, List.length_replicate] at hl
    exact (lt_irrefl _ hl).elim
  · refine ⟨v, ?_⟩
    rw [count, counted_header]

theorem read_lt (l : List Bool) (start h : ℕ) : read l start h < 2 ^ h := by
  simpa only [Bits.Wire.read, takeBits, List.length_ofFn] using decode_lt (takeBits l start h)

theorem put_read (l : List Bool) (start h : ℕ) :
    put h (read l start h) = takeBits l start h := by
  simpa only [Bits.Wire.read, takeBits, List.length_ofFn] using put_decode (takeBits l start h)

/-- The binary alphabet can always be taken to be the full range of the fields. -/
def build (k : ℕ) (l : List Bool) (h : valid k l) : Game k where
  m := clauses k l
  n := 2 ^ count l
  h := count l
  hm := h.2.1
  hh := h.1
  hn := le_rfl
  q i e := ⟨read l (questionPos k (count l) e.val i.val) (count l), read_lt _ _ _⟩
  t e := ((l[targetPos k (count l) e.val]?).getD false).toNat

theorem build_length (l : List Bool) (h : valid k l) : (build k l h).wire.length = l.length := by
  rw [Game.wire_length]
  exact h.total.symm

end XG.RatPoly.Parse
