import CycPointLattice

/-! The target alphabets may be different, and may contain new unused
letters. Only equalities of questions within each player matter. -/
namespace XG.Cyclic.Origin
noncomputable section

open Pointed (Away readAt gen)

section Reindex

variable {E A B : Type} (o : E) {u : E → A} {v : E → B}

/-- Extend the correspondence on used letters. At unused letters the
image can be the target base question itself. -/
theorem letter_map (o : E) (h : ∀ x y, u x = u y → v x = v y) :
    ∃ f : A → B, ∀ e, f (u e) = v e := by
  classical
  refine ⟨fun x => if hx : ∃ e, u e = x then v hx.choose else v o, ?_⟩
  intro e
  have he : ∃ y, u y = u e := ⟨e,rfl⟩
  simp only [dite_eq_left he]
  exact h _ _ he.choose_spec

theorem question_map (h : ∀ x y, u x = u y → v x = v y) :
    ∃ f : FreeGroup (Away (u o)) →* FreeGroup (Away (v o)),
      ∀ e, f (gen (u o) (u e)) = gen (v o) (v e) := by
  obtain ⟨g,hg⟩ := letter_map o h
  refine ⟨FreeGroup.lift fun a => gen (v o) (g a.val),?_⟩
  intro e
  by_cases he : u e = u o
  · rw [he,h _ _ he,Pointed.gen_self,Pointed.gen_self,map_one]
  · let a : Away (u o) := ⟨u e,he⟩
    rw [show gen (u o) (u e) = FreeGroup.of a from Pointed.gen_coe (u o) a,
      FreeGroup.lift_apply_of,show g a.val = v e from hg e]

end Reindex

section Generic

variable {k : ℕ} {E : Type} {A B : Fin k → Type} {p : ∀ i, E → A i}
  {p' : ∀ i, E → B i} (o : E)

theorem read_factors (i : Fin k) (h : ∀ x y, p i x = p i y → p' i x = p' i y) :
    ∃ f : FreeGroup (Away (p i o)) →* FreeGroup (Away (p' i o)),
      f.comp (readAt o p i) = readAt o p' i := by
  obtain ⟨f,hf⟩ := question_map o h
  refine ⟨f,Pointed.readAt_unique o p' i _ ?_⟩
  intro e
  rw [MonoidHom.comp_apply,Pointed.readAt_gen,hf]

/-- Equality of the equivalence relations on the columns, player by player. -/
def SameQuestions (p : ∀ i, E → A i) (p' : ∀ i, E → B i) : Prop :=
  ∀ i x y, p i x = p i y ↔ p' i x = p' i y

theorem readings_exact (h : SameQuestions p p') (i : Fin k) (w : FreeGroup (Away o)) :
    readAt o p i w = 1 ↔ readAt o p' i w = 1 := by
  obtain ⟨f,hf⟩ := read_factors (p := p) (p' := p') o i fun x y => (h i x y).mp
  obtain ⟨g,hg⟩ := read_factors (p := p') (p' := p) o i fun x y => (h i x y).mpr
  constructor
  · intro hx
    rw [← hf,MonoidHom.comp_apply,hx,map_one]
  · intro hx
    rw [← hg,MonoidHom.comp_apply,hx,map_one]

theorem readings_deep (h : SameQuestions p p') (i : Fin k) (w : FreeGroup (Away o)) (d : ℕ) :
    deep d (readAt o p i w) ↔ deep d (readAt o p' i w) := by
  obtain ⟨f,hf⟩ := read_factors (p := p) (p' := p') o i fun x y => (h i x y).mp
  obtain ⟨g,hg⟩ := read_factors (p := p') (p' := p) o i fun x y => (h i x y).mpr
  constructor
  · intro hx
    rw [← hf,MonoidHom.comp_apply]
    exact Pointed.deep_map f hx
  · intro hx
    rw [← hg,MonoidHom.comp_apply]
    exact Pointed.deep_map g hx

def used (p : ∀ i, E → A i) (i : Fin k) (e : E) : Set.range (p i) :=
  ⟨p i e,e,rfl⟩

theorem same_used (p : ∀ i, E → A i) : SameQuestions p (used p) :=
  fun _ _ _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

end Generic

variable {m n k : ℕ} (q : Table k m n) (o : Fin m) {B : Fin k → Type}
  {p : ∀ i, Fin m → B i}

theorem exact_relabel (h : SameQuestions q p) :
    exactAt q o = Pointed.lattice (fun w => ∀ i, readAt o p i w = 1) := by
  apply congrArg Pointed.lattice
  funext w
  exact propext (forall_congr' fun i => readings_exact o h i w)

theorem deep_relabel (h : SameQuestions q p) (d : ℕ) :
    deepAt q o d = Pointed.lattice (fun w => ∀ i, deep d (readAt o p i w)) := by
  apply congrArg Pointed.lattice
  funext w
  exact propext (forall_congr' fun i => readings_deep o h i w d)

theorem exact_used :
    exactAt q o = Pointed.lattice (fun w => ∀ i, readAt o (used q) i w = 1) :=
  exact_relabel q o (same_used q)

theorem deep_used (d : ℕ) :
    deepAt q o d = Pointed.lattice (fun w => ∀ i, deep d (readAt o (used q) i w)) :=
  deep_relabel q o (same_used q) d

end
end XG.Cyclic.Origin
