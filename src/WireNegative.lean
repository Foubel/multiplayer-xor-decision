import WireTable

/-! Negative certificates on raw input. Both the signs of the letters
and their projection to each player are explicit. -/
namespace XG.Wire
abbrev Word := List (ℕ × Bool)
variable (r : Raw)

def read (l : Word) (i : ℕ) : Word := l.map fun u => (ask r i u.1,u.2)
def parity (l : Word) : Bool := l.foldr (fun u b => sign r u.1 ^^ b) false
def Negative (l : Word) : Prop :=
  (∀ a ∈ l, a.1 < r.2.1) ∧ parity r l = true ∧
  ∀ i < r.1, FreeGroup.reduce (read r l i) = []

instance (l : Word) : Decidable (Negative r l) := by unfold Negative; infer_instance

def erase {m : ℕ} (u : Fin m × Bool) : ℕ × Bool := (u.1.val,u.2)

theorem lift_list {m : ℕ} (l : Word) (h : ∀ a ∈ l, a.1 < m) :
    ∃ a : List (Fin m × Bool), a.map erase = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons u l ih =>
    obtain ⟨a,rfl⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    refine ⟨(⟨u.1,h u (by simp)⟩,u.2)::a,rfl⟩

theorem parity_score (l : List (Fin r.2.1 × Bool)) :
    parity r (l.map erase) = bit (score (target r) (FreeGroup.mk l)).toAdd := by
  induction l with
  | nil => simp [parity,score,FreeGroup.lift_mk]
  | cons u l ih =>
    rw [List.map_cons]
    change (sign r u.1.val ^^ parity r (l.map erase)) = _
    rw [ih,← sign_target]
    rcases u with ⟨a,b⟩
    cases b <;> simp [score,FreeGroup.lift_mk,bit_add]

theorem projected (h : OK r) (l : List (Fin r.2.1 × Bool)) (i : Fin r.1) :
    FreeGroup.reduce (read r (l.map erase) i) = [] ↔
      FreeGroup.map (table r h i) (FreeGroup.mk l) = 1 := by
  have e : FreeGroup.mk (read r (l.map erase) i) =
      FreeGroup.map Fin.val (FreeGroup.map (table r h i) (FreeGroup.mk l)) := by
    simp only [read,List.map_map,FreeGroup.map.mk]
    rfl
  constructor
  · intro hx
    apply FreeGroup.map_injective Fin.val_injective
    rw [← e,map_one]
    exact FreeGroup.reduce.exact (L₂ := []) hx
  · intro hx
    rw [hx,map_one] at e
    exact FreeGroup.reduce.sound (L₂ := []) e

theorem negative_iff (h : OK r) (l : List (Fin r.2.1 × Bool)) :
    Negative r (l.map erase) ↔
      exactWord (table r h) (FreeGroup.mk l) ∧ score (target r) (FreeGroup.mk l) ≠ 1 := by
  have hv : ∀ a ∈ l.map erase, a.1 < r.2.1 := by
    intro a ha; obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha; exact a.1.isLt
  have eq : ∀ a : Multiplicative (ZMod 2), bit a.toAdd = true ↔ a ≠ 1 := by
    intro a; simp [bit]
  rw [Negative,parity_score,eq,and_iff_right hv,and_comm]
  exact and_congr_left' ⟨fun p i => (projected r h _ i).mp (p i i.isLt),
    fun p i hi => (projected r h _ ⟨i,hi⟩).mpr (p _)⟩

theorem negative_exists (h : OK r) :
    (∃ l, Negative r l) ↔ ¬Valid (table r h) (target r) := by
  constructor
  · rintro ⟨l,hl⟩ hv
    obtain ⟨a,rfl⟩ := lift_list l hl.1
    obtain ⟨he,hs⟩ := (negative_iff r h a).mp hl
    exact hs (hv _ he)
  · intro hn
    by_contra he
    apply hn
    rintro ⟨l⟩ hw
    by_contra hs
    exact he ⟨l.map erase,(negative_iff r h l).mpr ⟨hw,hs⟩⟩

end XG.Wire
