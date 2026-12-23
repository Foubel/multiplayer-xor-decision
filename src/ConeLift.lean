import ConePhases
import ConeNumbered
import ConeRead
import ConeInitial

/-! Assemblage du relèvement. Les entrées encore isolées sont la construction
des corrections locales des §§3–5 et (C1) sur chaque noyau. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} (q : Table k m n)

/-- Relèvement à partir des hypothèses sur la seule table courante. -/
theorem lift_table (corr : HasCorrections q) (fill : FillK q) (t : ℕ) (ht : 2 ≤ t)
    (w : FreeGroup (Fin m)) (hw : deepWord q (bound k t) w) :
    ∃ z, deep t z ∧ ∀ i, FreeGroup.map (q i) z = FreeGroup.map (q i) w := by
  by_cases hk : k = 0
  · subst k
    exact ⟨1, (delta_deep (by omega)).mp (Subgroup.one_mem _), fun i => Fin.elim0 i⟩
  let inst : NeZero k := ⟨hk⟩
  have hb : 0 < bound k t := Nat.lt_of_lt_of_le (by omega) (bound_ge _ _)
  have read (i : Fin k) := lift_read q i (bound k t) ((delta_deep hb).mpr (hw i))
  let v : Vertices k m := fun i => (read i).choose
  have d (i) : v i ∈ delta (FreeGroup (Fin m)) (bound k t) := (read i).choose_spec.1
  have h (i) : FreeGroup.map (q i) (v i) = FreeGroup.map (q i) w := (read i).choose_spec.2
  obtain ⟨α,a⟩ := auxiliary q w v h
  obtain ⟨σ,sk⟩ := initial a d
  obtain ⟨τ,last⟩ := sk.run a corr fill (k-2) ht
  obtain ⟨z,hz,hz'⟩ := last.extract (by omega)
  exact ⟨z,(delta_deep (by omega)).mp hz,fun i => (hz' i).trans (h i)⟩

theorem lifts (corr : ∀ {k m n} (q : Table k m n), HasCorrections q)
    (kill : ∀ {k m n} (q : Table k m n), KillTable q) : Lifts bound := by
  refine ⟨fun k t _ => bound_ge k t, ?_⟩
  intro k m n q
  exact lift_table q (corr q) (fillK q (kill q))

#print axioms XG.Grid.lift_table
#print axioms XG.Grid.lifts

end
end XG.Grid
