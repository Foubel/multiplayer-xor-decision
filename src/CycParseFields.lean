import CycParseDef

/-! Exact offsets of the modulus, targets and questions. -/
namespace XG.Cyclic.Parse
open Bits.Wire

def stride (k h : ℕ) := (k+1) * h
def start (h : ℕ) := h + 1 + h
def targetPos (k h e : ℕ) := start h + e * stride k h
def questionPos (k h e i : ℕ) := targetPos k h e + h + i * h

theorem stride_pos (k : ℕ) {h : ℕ} (hh : 0 < h) : 0 < stride k h :=
  Nat.mul_pos (Nat.succ_pos k) hh

private theorem flatten_at {m d : ℕ} (f : Fin m → List Bool) (hf : ∀ i, (f i).length = d)
    (e : Fin m) (r : ℕ) (hr : r < d) :
    (List.ofFn f).flatten[e.val*d+r]? = (f e)[r]? := by
  induction m with
  | zero => exact Fin.elim0 e
  | succ m ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases e using Fin.cases with
    | zero =>
      rw [Fin.val_zero,zero_mul,zero_add,List.getElem?_append_left (by rw [hf]; exact hr)]
    | succ e =>
      rw [Fin.val_succ,Nat.succ_mul,List.getElem?_append_right (by rw [hf]; omega),hf,
        show e.val*d+d+r-d = e.val*d+r by omega]
      exact ih (fun i => f i.succ) (fun _ => hf _) e

private theorem read_of_at (l : List Bool) (pos h x : ℕ) (hx : x < 2 ^ h)
    (hat : ∀ j < h, l[pos+j]? = (put h x)[j]?) : read l pos h = x := by
  have eq : takeBits l pos h = put h x := by
    apply List.ext_getElem
    · simp [takeBits]
    intro j _ hj
    have hh : j < h := by simpa using hj
    simp only [takeBits,List.getElem_ofFn,hat j hh,List.getElem?_eq_getElem hj,Option.getD_some]
  exact (congrArg decode eq).trans (decode_put _ _ hx)

theorem target_end_of_block {k h e n : ℕ} (hB : targetPos k h e + stride k h ≤ n) :
    targetPos k h e + h ≤ n := by
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left h (Nat.succ_pos k)) _).trans hB

theorem question_end_of_block {k h e n : ℕ} (hB : targetPos k h e + stride k h ≤ n)
    (i : Fin k) : questionPos k h e i.val + h ≤ n := by
  refine le_trans ?_ hB
  rw [questionPos,add_assoc,← Nat.succ_mul,add_assoc,stride,Nat.succ_mul k]
  have := Nat.mul_le_mul_right h i.isLt
  omega

namespace Game
variable {k : ℕ} (s : Game k)

theorem block_end (e : Fin s.m) :
    targetPos k s.h e.val + stride k s.h ≤ s.wire.length := by
  rw [wire_length,targetPos,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ e.isLt) _

theorem target_end (e : Fin s.m) : targetPos k s.h e.val + s.h ≤ s.wire.length :=
  target_end_of_block (s.block_end e)

theorem question_end (e : Fin s.m) (i : Fin k) :
    questionPos k s.h e.val i.val + s.h ≤ s.wire.length :=
  question_end_of_block (s.block_end e) i

theorem modulus_at (j : ℕ) (hj : j < s.h) :
    s.wire[s.h+1+j]? = (put s.h s.r)[j]? := by
  have hl : (header s.h).length = s.h + 1 := by simp [header]
  rw [wire,List.getElem?_append_right (by omega),hl,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hj)]

theorem block_at (e : Fin s.m) (r : ℕ) (hr : r < stride k s.h) :
    s.wire[targetPos k s.h e.val + r]? = (s.block e)[r]? := by
  have hl : (header s.h ++ put s.h s.r).length = start s.h := by simp [header,start]; omega
  rw [wire,← List.append_assoc,targetPos,add_assoc,List.getElem?_append_right (by omega),hl,
    Nat.add_sub_cancel_left]
  exact flatten_at s.block s.block_length e r hr

theorem target_at (e : Fin s.m) (j : ℕ) (hj : j < s.h) :
    s.wire[targetPos k s.h e.val + j]? = (put s.h (s.t e).val)[j]? := by
  rw [s.block_at e _ (hj.trans_le (Nat.le_mul_of_pos_left s.h (Nat.succ_pos k))),
    block,List.getElem?_append_left (by simpa using hj)]

theorem question_at (e : Fin s.m) (i : Fin k) (j : ℕ) (hj : j < s.h) :
    s.wire[questionPos k s.h e.val i.val + j]? = (put s.h (s.q i e).val)[j]? := by
  have h : i.val*s.h+j < k*s.h := by
    have := Nat.mul_le_mul_right s.h i.isLt
    rw [Nat.succ_mul] at this
    omega
  have hi : i.val < (s.questions e).length := by simp
  rw [questionPos,show targetPos k s.h e.val + s.h + i.val*s.h + j =
      targetPos k s.h e.val + (s.h + (i.val*s.h+j)) by omega,
    s.block_at e _ (by rw [stride,Nat.succ_mul]; omega),block,
    List.getElem?_append_right (by rw [put_length]; omega),put_length,Nat.add_sub_cancel_left,
    payload_at _ _ _ _ hi hj]
  simp only [questions,List.getElem_ofFn]

theorem read_modulus : read s.wire (s.h+1) s.h = s.r :=
  read_of_at _ _ _ _ s.hrh s.modulus_at

theorem read_target (e : Fin s.m) :
    read s.wire (targetPos k s.h e.val) s.h = (s.t e).val :=
  read_of_at _ _ _ _ ((ZMod.val_lt _).trans s.hrh) (s.target_at e)

theorem read_question (e : Fin s.m) (i : Fin k) :
    read s.wire (questionPos k s.h e.val i.val) s.h = (s.q i e).val :=
  read_of_at _ _ _ _ ((s.q i e).isLt.trans_le s.hn) (s.question_at e i)

end Game
end XG.Cyclic.Parse

