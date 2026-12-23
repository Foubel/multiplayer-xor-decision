import CostParseDef

/- Offsets and reads for interleaved clauses of a fixed-width table. -/
namespace XG.RatPoly.Parse
open Bits.Wire

def stride (k h : ℕ) := 1 + k * h
def targetPos (k h e : ℕ) := h + 1 + e * stride k h
def questionPos (k h e i : ℕ) := targetPos k h e + 1 + i * h

theorem stride_pos (k h : ℕ) : 0 < stride k h := by unfold stride; omega

private theorem flatten_at {m d : ℕ} (f : Fin m → List Bool) (hf : ∀ i, (f i).length = d)
    (e : Fin m) (r : ℕ) (hr : r < d) :
    (List.ofFn f).flatten[e.val*d+r]? = (f e)[r]? := by
  induction m with
  | zero => exact Fin.elim0 e
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases e using Fin.cases with
    | zero =>
      rw [Fin.val_zero, zero_mul, zero_add, List.getElem?_append_left (by rw [hf]; exact hr)]
    | succ e =>
      rw [Fin.val_succ, Nat.succ_mul, List.getElem?_append_right (by rw [hf]; omega), hf,
        show e.val*d+d+r-d = e.val*d+r by omega]
      exact ih (fun i => f i.succ) (fun _ => hf _) e

namespace Game
variable {k : ℕ} (s : Game k)

theorem block_end (e : Fin s.m) :
    targetPos k s.h e.val + stride k s.h ≤ s.wire.length := by
  rw [wire_length, targetPos, add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ e.isLt) _

theorem target_lt (e : Fin s.m) : targetPos k s.h e.val < s.wire.length := by
  have := s.block_end e
  have := stride_pos k s.h
  omega

theorem question_end (e : Fin s.m) (i : Fin k) :
    questionPos k s.h e.val i.val + s.h ≤ s.wire.length := by
  refine le_trans ?_ (s.block_end e)
  rw [questionPos, add_assoc, ← Nat.succ_mul, add_assoc, stride]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ i.isLt) _) _

theorem block_at (e : Fin s.m) (r : ℕ) (hr : r < stride k s.h) :
    s.wire[targetPos k s.h e.val + r]? = (s.block e)[r]? := by
  have hl : (header s.h).length = s.h + 1 := by simp [header]
  rw [wire, targetPos, add_assoc, List.getElem?_append_right (by omega), hl,
    Nat.add_sub_cancel_left]
  exact flatten_at s.block s.block_length e r hr

theorem target_at (e : Fin s.m) :
    s.wire[targetPos k s.h e.val]? = some (decide ((s.t e).val = 1)) := by
  exact s.block_at e 0 (stride_pos _ _)

theorem question_at (e : Fin s.m) (i : Fin k) (j : ℕ) (hj : j < s.h) :
    s.wire[questionPos k s.h e.val i.val + j]? = (put s.h (s.q i e).val)[j]? := by
  have h : i.val*s.h+j < k*s.h := by
    have := Nat.mul_le_mul_right s.h i.isLt
    rw [Nat.succ_mul] at this
    omega
  have hi : i.val < (s.questions e).length := by simp
  rw [questionPos, show targetPos k s.h e.val + 1 + i.val*s.h + j =
      targetPos k s.h e.val + (i.val*s.h+j+1) by omega,
    s.block_at e _ (by unfold stride; omega), block, List.getElem?_cons_succ,
    payload_at _ _ _ _ hi hj]
  simp only [questions, List.getElem_ofFn]

theorem read_question (e : Fin s.m) (i : Fin k) :
    read s.wire (questionPos k s.h e.val i.val) s.h = (s.q i e).val := by
  have eq : takeBits s.wire (questionPos k s.h e.val i.val) s.h =
      put s.h (s.q i e).val := by
    apply List.ext_getElem
    · simp [takeBits]
    intro j h h'
    have hj : j < s.h := by simpa using h'
    simp only [takeBits, List.getElem_ofFn, s.question_at e i j hj,
      List.getElem?_eq_getElem h', Option.getD_some]
  exact (congrArg decode eq).trans (decode_put _ _ ((s.q i e).isLt.trans_le s.hn))

theorem read_target (e : Fin s.m) :
    (s.wire[targetPos k s.h e.val]'(s.target_lt e)).toNat = (s.t e).val := by
  have h := s.target_at e
  rw [List.getElem?_eq_getElem (s.target_lt e), Option.some.injEq] at h
  rw [h]
  have := ZMod.val_lt (s.t e)
  by_cases h : (s.t e).val = 1 <;> simp [h]
  omega

end Game
end XG.RatPoly.Parse
