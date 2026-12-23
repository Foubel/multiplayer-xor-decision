import TapeDecision
import Mathlib.Computability.Primrec.List

/-! A compact tape interface. An initial one before the data is a length
sentinel, preserving even an all-zero word. The tape representation after
two fixed cells is exactly the given bit string. -/
namespace XG.Tape
open Turing PartrecToTM2 Primrec

def next (a : ℕ) (b : Bool) : ℕ := a + a + b.toNat
def write (l : List Bool) := l.foldl next 1
def strip (a : ℕ × List Bool) : ℕ × List Bool :=
  if 1 < a.1 then (a.1 / 2, Decidable.decide (a.1 % 2 = 1) :: a.2) else a

def read (n : ℕ) := (strip^[n] (n,[])).2

theorem strip_primrec : Primrec strip := by
  refine Primrec.ite (nat_lt.comp (.const 1) fst)
    ((nat_div.comp fst (.const 2)).pair (list_cons.comp ?_ snd)) .id
  have he : PrimrecPred (fun z : ℕ × List Bool => z.1 % 2 = 1) :=
    Primrec.eq.comp (nat_mod.comp fst (.const 2)) (.const 1)
  exact he.decide

theorem read_primrec : Primrec read :=
  snd.comp (nat_iterate (h := fun _ p => strip p) .id
    (Primrec.id.pair (.const [])) (strip_primrec.comp snd).to₂)

theorem write_append (l : List Bool) (b : Bool) :
    write (l ++ [b]) = next (write l) b := by simp [write]

theorem write_gt (l : List Bool) : l.length < write l := by
  induction l using List.reverseRecOn with
  | nil => exact Nat.zero_lt_one
  | append_singleton l a ih =>
    rw [List.length_append,List.length_singleton,write_append]
    unfold next
    omega

theorem strip_many (l t : List Bool) (n : ℕ) (h : l.length ≤ n) :
    strip^[n] (write l,t) = (1,l ++ t) := by
  induction l using List.reverseRecOn generalizing n t with
  | nil =>
    have e : strip (1,t) = (1,t) := rfl
    exact Function.iterate_fixed e n
  | append_singleton l b ih =>
    rw [List.length_append,List.length_singleton] at h
    obtain _|n := n
    · omega
    rw [Function.iterate_succ_apply,write_append]
    have hn := write_gt l
    have hs : strip (next (write l) b,t) = (write l,b::t) := by
      have hh : 1 < next (write l) b := by unfold next; omega
      simp only [strip,hh,ite_true]
      cases b <;> simp [next]
      · omega
      · exact ⟨by omega,decide_eq_true (by omega)⟩
    rw [hs,ih (b::t) n (by omega)]
    simp

theorem read_write (l : List Bool) : read (write l) = l := by
  rw [read,strip_many _ _ _ (write_gt _).le,List.append_nil]

end XG.Tape
