import CycEffect

/-! Extend every operator except one measurement diagonally. Commuta-
tion within a player is neither assumed nor used for the construction. -/
namespace XG.Cyclic.SingleDilation
noncomputable section
universe u v
variable {k n r : ℕ} [NeZero r]
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {S : ZMod r → V →L[ℂ] V} (E : SingleDilation S W)

theorem diag_pvm {P : ZMod r → V →L[ℂ] V} (h : Projections P) :
    Projections (fun a => E.diag (P a)) := by
  refine ⟨fun a => E.adj _ (h.adj a),?_,?_⟩
  · intro a b
    rw [← map_mul, h.pair]
    split <;> simp
  · rw [← map_sum,h.unit,map_one]

variable (M : POVM k n r V) (c : Fin k × Fin n)

def lifted (i : Fin k) (x : Fin n) (a : ZMod r) :=
  if (i,x) = c then E.Q a else E.diag (M.P i x a)

theorem lifted_pvm (i : Fin k) (x : Fin n) (h : (i,x) = c ∨ Projections (M.P i x)) :
    Projections (E.lifted M c i x) := by
  by_cases e : (i,x) = c
  · unfold lifted
    simp only [e,ite_true]
    exact E.pvm
  · unfold lifted
    simp only [e,ite_false]
    exact E.diag_pvm (h.resolve_left e)

def Cover (S : ZMod r → V →L[ℂ] V) (M : POVM k n r V) (c : Fin k × Fin n) :=
  ∀ T, (∀ a, Commute (M.P c.1 c.2 a) T) → ∀ a, Commute (S a) T

theorem lifted_cross (hc : Cover S M c)
    (i j : Fin k) (h : i ≠ j) (x y : Fin n) (a b : ZMod r) :
    Commute (E.lifted M c i x a) (E.lifted M c j y b) := by
  by_cases e : (i,x) = c
  · subst c
    have hg : (j,y) ≠ (i,x) := fun eq => h (congrArg Prod.fst eq.symm)
    rw [lifted,ite_eq_left rfl,lifted,ite_eq_right hg]
    exact E.cross _ (hc _ (fun z => M.cross i j h x y z b)) _
  rw [lifted,ite_eq_right e]
  by_cases f : (j,y) = c
  · subst c
    rw [lifted,ite_eq_left rfl]
    exact (E.cross _ (hc _ (fun z => M.cross j i h.symm y x z a)) _).symm
  rw [lifted,ite_eq_right f]
  exact (M.cross i j h x y a b).map E.diag

def promote (hc : Cover S M c) : POVM k n r W where
  ξ := E.embed M.ξ
  unit := (E.embed.norm_map _).trans M.unit
  P := E.lifted M c
  total i x := by
    by_cases h : (i,x) = c
    · exact (E.lifted_pvm M c _ _ (.inl h)).unit
    simp only [lifted,ite_eq_right h,← map_sum,M.total,map_one]
  adj i x a := by
    by_cases h : (i,x) = c
    · exact (E.lifted_pvm M c _ _ (.inl h)).adj a
    rw [lifted,ite_eq_right h]
    exact E.adj _ (M.adj _ _ _)
  pos i x a := by
    by_cases h : (i,x) = c
    · exact (E.lifted_pvm M c _ _ (.inl h)).good a
    rw [lifted,ite_eq_right h]
    exact E.pos _ (M.pos _ _ _)
  cross := E.lifted_cross M c hc

end
end XG.Cyclic.SingleDilation
