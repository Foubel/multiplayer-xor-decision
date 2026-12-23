import LatProjection
import CycSearchCode

/-! A raw input for exponent membership is a table with a query word.
The word simply records its integral signed vector. The targets in the
table are ignored. -/
namespace XG.Lat.Query
open Cyclic.Code
open Wire (Word erase)
abbrev Data := Raw × Word
variable {k m n r : ℕ}

def input (q : Table k m n) (u : List (Fin m × Bool)) : Data :=
  (pack (r := 2) q 0,u.map erase)

def OK (a : Data) : Prop := Cyclic.Code.OK a.1 ∧ ∀ z ∈ a.2, z.1 < a.1.2.1
instance (a : Data) : Decidable (OK a) := by unfold OK; infer_instance

theorem ok_input (q : Table k m n) (u : List (Fin m × Bool)) : OK (input q u) := by
  refine ⟨pack_ok _ _ le_rfl,?_⟩
  intro z hz
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hz
  exact p.1.isLt

def amountOf (l : Word) (e : ℕ) (b : Bool) :=
  l.foldr (fun a z => if a = (e,b) then z + 1 else z) 0

def Equal (m : ℕ) (u v : Word) := ∀ e < m,
  amountOf u e true + amountOf v e false = amountOf v e true + amountOf u e false

instance (m : ℕ) (u v : Word) : Decidable (Equal m u v) := by unfold Equal; infer_instance

noncomputable def vector (u : List (Fin m × Bool)) :=
  (exponents _ (FreeGroup.mk u)).toAdd

theorem counts (u : List (Fin m × Bool)) (e : Fin m) :
    (amountOf (u.map erase) e.val true : ℤ) - amountOf (u.map erase) e.val false = vector u e := by
  induction u with
  | nil => simp [amountOf,vector,exponents,FreeGroup.lift_mk]
  | cons a u ih =>
    obtain ⟨p,b⟩ := a
    unfold vector exponents at ih ⊢
    rw [FreeGroup.lift_mk] at ih
    unfold amountOf at ih
    cases b <;> by_cases he : p = e <;>
      simp only [amountOf, List.map_cons,List.foldr_cons,erase,Prod.mk.injEq,Fin.val_inj,
        FreeGroup.lift_mk,List.prod_cons] <;> simp [he,Ne.symm] at * <;> omega

theorem equal_iff (u v : List (Fin m × Bool)) :
    Equal m (u.map erase) (v.map erase) ↔ vector u = vector v := by
  constructor
  · intro h
    funext i
    rw [← counts,← counts]
    have := h i.val i.isLt
    omega
  · intro h e he
    have := (counts u ⟨e,he⟩).trans ((congrFun h _).trans (counts v _).symm)
    change (amountOf (u.map erase) e true : ℤ) - amountOf (u.map erase) e false =
      (amountOf (v.map erase) e true : ℤ) - amountOf (v.map erase) e false at this
    omega

def Accepts (a : Data) (l : Word) : Prop :=
  (∀ p ∈ l, p.1 < a.1.2.1) ∧ Equal a.1.2.1 a.2 l ∧
  ∀ i < a.1.1, FreeGroup.reduce (Wire.read (base a.1) l i) = []

instance (a : Data) (l : Word) : Decidable (Accepts a l) := by unfold Accepts; infer_instance

theorem accepts (a : Raw) (h : Cyclic.Code.OK a) (u l : List (Fin a.2.1 × Bool)) :
    Accepts (a,u.map erase) (l.map erase) ↔
      vector u = vector l ∧ exactWord (table a h) (FreeGroup.mk l) := by
  have hv : ∀ p ∈ l.map erase, p.1 < a.2.1 := by
    intro p hp
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
    exact v.1.isLt
  simp only [Accepts,and_iff_right hv,equal_iff]
  exact and_congr_right' ⟨fun p i => (Wire.projected (base a) h.2.1 _ i).mp (p i i.isLt),
    fun p i hi => (Wire.projected (base a) h.2.1 _ ⟨i,hi⟩).mpr (p _)⟩

theorem found_iff (a : Raw) (h : Cyclic.Code.OK a) (u : List (Fin a.2.1 × Bool)) :
    (∃ l, Accepts (a,u.map erase) l) ↔ vector u ∈ relations (table a h) := by
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨v,rfl⟩ := Wire.lift_list l hl.1
    obtain ⟨hv,he⟩ := (accepts _ h u v).mp hl
    exact ⟨_,he,hv.symm⟩
  · rintro ⟨⟨l⟩,hl,he⟩
    exact ⟨_,(accepts _ h u l).mpr ⟨he.symm,hl⟩⟩

end XG.Lat.Query
