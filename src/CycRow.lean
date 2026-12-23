import CycInflate

/-! The matching register occurs at most once in a played tuple.
All other operators are diagonal on that register. -/
namespace XG.Cyclic.SingleDilation
noncomputable section
universe u v
variable {k n r : ℕ} [NeZero r]
variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable {S : ZMod r → V →L[ℂ] V} (E : SingleDilation S W)
variable (M : POVM k n r V) (c : Fin k × Fin n)
variable (x : Fin k → Fin n) (a : Fin k → ZMod r)

theorem diag_suffix (l : List (Fin k)) (h : c.1 ∉ l) (y : V) :
    (l.map (fun i => E.lifted M c i (x i) (a i))).prod (E.embed y) =
      E.embed ((l.map fun i => M.P i (x i) (a i)).prod y) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at h
    have e : (i,x i) ≠ c := fun he => h.1 (congrArg Prod.fst he.symm)
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      mul_apply_eq_comp,mul_apply_eq_comp,
      ih h.2,lifted,ite_eq_right e,E.act]

theorem compression (hs : ∀ a, S a * S a = M.P c.1 c.2 a)
    (l : List (Fin k)) (h : l.Nodup) (z y : V) :
    inner ℂ (E.embed z) ((l.map fun i => E.lifted M c i (x i) (a i)).prod (E.embed y)) =
      inner ℂ z ((l.map fun i => M.P i (x i) (a i)).prod y) := by
  induction l generalizing z with
  | nil => exact E.embed.inner_map_map _ _
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,mul_apply_eq_comp,
      mul_apply_eq_comp]
    by_cases he : (i,x i) = c
    · subst c
      rw [E.diag_suffix M _ x a l hi, lifted, ite_eq_left rfl, E.comp, ← mul_apply_eq_comp, hs]
    · rw [lifted,ite_eq_right he,← E.adj _ (M.adj _ _ _),E.act,
        ← M.adj _ _ _,ih hl]

theorem probability (hc : Cover S M c) (hs : ∀ a, S a * S a = M.P c.1 c.2 a) :
    (E.promote M c hc).probability = M.probability := by
  funext x a
  exact congrArg Complex.re
    (E.compression M c x a hs _ (List.nodup_finRange k) M.ξ M.ξ)

#print axioms probability
end
end XG.Cyclic.SingleDilation
