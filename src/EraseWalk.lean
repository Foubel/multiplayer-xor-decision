import EraseFilter

/-! Prefix pruning for both objectives. Parity pruning is invalid
after erasure. Only the exact reduced residual length is used. -/
namespace XG.Marked.Filter
open XG.LiftRun (Raw alphabet)
open XG.Wire (Word)

variable (a : Raw) (w : Word) (test : Word → Bool)

def Fits (p : Word) (n : ℕ) : Prop :=
  ∀ i < a.1, (FreeGroup.reduce (FreeGroup.invRev (obs a i p) ++ obs a i w)).length ≤ n

instance (p : Word) (n : ℕ) : Decidable (Fits a w p n) := by unfold Fits; infer_instance

def OK : Prop := ∀ v, test v = true → ∀ i < a.1,
  FreeGroup.mk (obs a i v) = FreeGroup.mk (obs a i w)

def walk : ℕ → Word → Option Word
  | 0, p => if test p then some p else none
  | n+1, p => (alphabet a.2.1).findSome? fun u =>
    if Fits a w (p++[u]) n then walk n (p++[u]) else none

def find (d : ℕ) : Option Word := if Fits a w [] d then walk a w test d [] else none

variable (ht : OK a w test)
include ht

theorem suffix (p s : Word) (h : test (p++s) = true) : Fits a w p s.length := by
  intro i hi
  have H := ht (p++s) h i hi
  rw [app,←FreeGroup.mul_mk] at H
  rw [←FreeGroup.toWord_mk,←FreeGroup.mul_mk,←FreeGroup.inv_mk,←H,inv_mul_cancel_left,
    FreeGroup.toWord_mk]
  exact FreeGroup.reduce.red.length_le.trans (size a i s)

theorem walk_eq (d : ℕ) (p : Word) :
    walk a w test d p =
      Size.Visit.rows (Size.Visit.elems (alphabet a.2.1)) d
        (fun v => if test (p++v) then some (p++v) else none) := by
  induction d generalizing p with
  | zero => rw [walk,Size.Visit.rows,List.append_nil]
  | succ n ih =>
    rw [walk,Size.Visit.rows,Size.Visit.elems]
    apply Size.Visit.find_congr
    intro u _
    split
    · rw [ih]
      simp only [List.append_assoc,List.singleton_append]
    · rename_i hn
      symm
      rw [Size.Visit.rows_eq (alphabet a.2.1) _ (Size.Visit.elems _) (fun _ => rfl)]
      apply List.findSome?_eq_none_iff.mpr
      intro v hv
      apply ite_eq_right
      intro hg
      apply hn
      rw [← (Size.Enum.rows_shape hv).1]
      apply suffix a w test ht
      simpa only [List.append_assoc,List.singleton_append] using hg

theorem find_eq (d : ℕ) :
    find a w test d = (Size.Enum.rows (alphabet a.2.1) d).find? test := by
  rw [find]
  split
  · rw [walk_eq a w test ht,Size.Visit.rows_eq (alphabet a.2.1) _
      (Size.Visit.elems _) (fun _ => rfl),←Size.Visit.find_eq]
    simp
  · rename_i hn
    symm
    apply List.find?_eq_none.mpr
    intro u hu h
    apply hn
    rw [←(Size.Enum.rows_shape hu).1]
    exact suffix a w test ht [] u (by simpa)

#print axioms find_eq
end XG.Marked.Filter
