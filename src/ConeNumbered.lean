import Cone
import ConeSimp
import ConeFill

/-! Raccord de (C1) pour les noyaux concrets au remplissage des bords
dans les sous-groupes par axes. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} (q : Table k m n)

def KillTable : Prop := ∀ S : Finset (Fin k), (ops q S).C1

theorem numbered (kill : KillTable q) : Numbered q := by
  intro S d h hh a ha compat
  let v (i : ℕ) : BK q S (d+1) :=
    if hi : i ≤ d+2 then ⟨a i,rel_A (ha i hi)⟩ else 1
  have eq (i) (hi : i ≤ d+2) : (v i).1 = a i := by simp [v,hi]
  have hv (i) (hi : i ≤ d+2) : v i ∈ delta (BK q S (d+1)) (coneQ (d+1) h) := by
    obtain ⟨hx,hz⟩ := mem_rel.mp (ha i hi)
    rwa [show v i = ⟨a i,hx⟩ from Subtype.ext (eq i hi)]
  have cv (i j) (hij : i ≤ j) (hj : j ≤ d+1) :
      (ops q S).d d i (v (j+1)) = (ops q S).d d j (v i) := by
    apply Subtype.ext
    change pull q (skip d i) (v (j+1)).1 = pull q (skip d j) (v i).1
    rw [eq (j+1) (by omega),eq i (by omega),compat i j hij hj]
  obtain ⟨z,hz,hv'⟩ := (ops q S).fill (kill S) d h hh v hv cv
  exact ⟨z.1, ⟨z,hz,rfl⟩, fun i hi => (congrArg Subtype.val (hv' i hi)).trans (eq i hi)⟩

theorem fillK (kill : KillTable q) : FillK q := (numbered q kill).fillK

#print axioms XG.Grid.fillK

end
end XG.Grid
