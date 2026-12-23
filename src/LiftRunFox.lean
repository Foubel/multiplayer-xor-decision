import AugFoxFil
import WireNegative

/-! An integral group-ring element is represented by a list of words
with signs. Multiplicities are intentional. Each Fox derivative is
another such list, computed without forming a quotient. -/
namespace XG.LiftRun.Fox
open Wire (Word)
open XG.Aug

abbrev Letter := ℕ × Bool
abbrev Term := Word × Bool
abbrev Poly := List Term

/-- Distinguish the sign of a summand from the letters within its word. -/
def negate (p : Poly) : Poly := p.map fun z => (z.1,!z.2)

def prepend (u : Letter) (p : Poly) : Poly := p.map fun z => (u::z.1,z.2)

def single (i : ℕ) (u : Letter) : Poly :=
  if u.1 = i then if u.2 then [([],true)] else [([u],false)] else []

def word (i : ℕ) (w : Word) : Poly :=
  w.foldr (fun u p => single i u ++ prepend u p) []

def term (i : ℕ) (z : Term) : Poly :=
  if z.2 then word i z.1 else negate (word i z.1)

def derive (p : Poly) (i : ℕ) : Poly := p.flatMap (term i)

def letters (p : Poly) : List ℕ := p.flatMap fun z => z.1.map Prod.fst

theorem word_absent {w : Word} {i : ℕ} (h : i ∉ w.map Prod.fst) : word i w = [] := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [List.map_cons,List.mem_cons,not_or] at h
    change single i u ++ prepend u (word i w) = []
    rw [ih h.2,single,ite_eq_right (Ne.symm h.1)]
    rfl

theorem derive_absent {p : Poly} {i : ℕ} (h : i ∉ letters p) : derive p i = [] := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    change i ∉ z.1.map Prod.fst ++ letters p at h
    rw [List.mem_append,not_or] at h
    change term i z ++ derive p i = []
    rw [term,word_absent h.1,ih h.2]
    split <;> rfl

/-- The two counts avoid any choice of coding of signed integers. -/
def counts (p : Poly) : ℕ × ℕ :=
  p.foldr (fun z c => if z.2 then (c.1+1,c.2) else (c.1,c.2+1)) (0,0)

def balanced (p : Poly) : Bool := decide ((counts p).1 = (counts p).2)

def input (w : Word) : Poly := [(w,true),([],false)]

noncomputable section

abbrev F := FreeGroup ℕ
abbrev basis : FreeGroupBasis ℕ F := FreeGroupBasis.ofFreeGroup ℕ

def unitTerm (z : Term) : ZR F :=
  if z.2 then atom (FreeGroup.mk z.1) else -atom (FreeGroup.mk z.1)

def value (p : Poly) : ZR F := (p.map unitTerm).sum

@[simp] theorem value_nil : value [] = 0 := rfl
theorem value_cons (z : Term) (p : Poly) : value (z::p) = unitTerm z + value p := rfl

theorem value_append (p q : Poly) : value (p ++ q) = value p + value q := by
  simp [value]

theorem value_input (w : Word) : value (input w) = diff (FreeGroup.mk w) := by
  simp [input,value_cons,unitTerm,← FreeGroup.one_eq_mk,Aug.diff_eq,sub_eq_add_neg]

theorem value_negate (p : Poly) : value (negate p) = -value p := by
  induction p with
  | nil => exact neg_zero.symm
  | cons z p ih =>
    change value ((z.1,!z.2)::negate p) = _
    rw [value_cons,ih,value_cons,neg_add]
    cases h : z.2 <;> simp [unitTerm,h]

theorem value_prepend (u : Letter) (p : Poly) :
    value (prepend u p) = atom (FreeGroup.mk [u]) * value p := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons z p ih =>
    change value ((u::z.1,z.2)::prepend u p) = _
    rw [value_cons,ih,value_cons,mul_add]
    have hu : FreeGroup.mk (u::z.1) = FreeGroup.mk [u] * FreeGroup.mk z.1 := rfl
    unfold unitTerm
    change (if z.2 then atom (FreeGroup.mk (u::z.1)) else -atom (FreeGroup.mk (u::z.1))) + _ = _
    rw [hu,atom_mul]
    split <;> simp

theorem value_single (i : ℕ) (u : Letter) :
    value (single i u) = track basis (FreeGroup.mk [u]) i := by
  obtain ⟨j,b⟩ := u
  cases b
  · change value (single i (j,false)) = track basis (basis j)⁻¹ i
    rw [track_inv,track_gen,Finsupp.neg_apply,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
    by_cases h : j = i
    · simp [single,h,value_cons,unitTerm]
      rfl
    · simp [single,h]
  · change value (single i (j,true)) = track basis (basis j) i
    rw [track_gen,Finsupp.single_apply]
    by_cases h : j = i <;> simp [single,h,value_cons,unitTerm,← FreeGroup.one_eq_mk]

theorem value_word (i : ℕ) (w : Word) :
    value (word i w) = track basis (FreeGroup.mk w) i := by
  induction w with
  | nil => change 0 = track basis 1 i; simp
  | cons u w ih =>
    change value (single i u ++ prepend u (word i w)) =
      track basis (FreeGroup.mk [u] * FreeGroup.mk w) i
    rw [value_append,value_single,value_prepend,ih,track_mul,Finsupp.add_apply,
      Finsupp.smul_apply,smul_eq_mul]

theorem value_term (i : ℕ) (z : Term) :
    value (term i z) = fox basis (unitTerm z) i := by
  unfold term unitTerm
  split
  · rw [value_word,fox_atom]
  · rw [value_negate,value_word,map_neg,Finsupp.neg_apply,fox_atom]

theorem value_derive (p : Poly) (i : ℕ) :
    value (derive p i) = fox basis (value p) i := by
  induction p with
  | nil => change 0 = fox basis 0 i; simp
  | cons z p ih =>
    change value (term i z ++ derive p i) = _
    rw [value_append,value_term,ih,value_cons,map_add,Finsupp.add_apply]

theorem eps_counts (p : Poly) :
    eps F (value p) = ((counts p).1 : ℤ) - (counts p).2 := by
  induction p with
  | nil => simp [counts]
  | cons z p ih =>
    rw [value_cons,map_add,ih]
    by_cases h : z.2 = true <;> simp [unitTerm,counts,h] <;> omega

theorem balanced_iff (p : Poly) : balanced p = true ↔ eps F (value p) = 0 := by
  rw [balanced,decide_eq_true_eq,eps_counts,sub_eq_zero,Int.ofNat_inj]

end
end XG.LiftRun.Fox
