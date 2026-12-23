import LatInhomogeneous
import LatRun

/-! Agreement of three interfaces to the integral membership problem.
For the direct algorithm no raw coding of a matrix is required. -/
namespace XG.Lat
open Query
variable {k m n : ℕ}

theorem algorithms_agree (q : Table k m n) (x : Fin m → ℤ) :
    member q x = (answer q x).1.isSome ∧
    member q x = acceptsCode (Encodable.encode (input q (represent x))) := by
  constructor <;> apply Bool.eq_iff_iff.mpr
  · rw [member_iff,decide_iff]
  · rw [member_family,(code _ _).2]

theorem exact_representative (q : Table k m n) (u : List (Fin m × Bool))
    (h : deepWord q (Grid.bound k 2) (FreeGroup.mk u)) :
    ∃ w : List (Fin m × Bool), query (input q u) = (some (w.map Wire.erase),none) ∧
      exactWord q (FreeGroup.mk w) ∧ vector w = vector u ∧
        ∀ v : List (Fin m × Bool), exactWord q (FreeGroup.mk v) → vector v = vector u →
          w.length ≤ v.length := by
  apply (characterization q u).2.1.mp
  rw [XG.certificate.1 q]
  exact ⟨_,h,rfl⟩

theorem dual_certificate (q : Table k m n) (x : Fin m → ℤ) :
    member q x = false ↔
      ∃ (r : ℕ) (t : Fin m → ZMod r), answer q x = (none,some (r,entriesOf t)) ∧ 2 ≤ r ∧
        Cyclic.Valid q t ∧ ∑ e, x e • t e ≠ 0 ∧
        ∃ w : Cyclic.Code.Model, Cyclic.Code.extract (Cyclic.Code.pack q t) = some w ∧
          Cyclic.Code.Positive (Cyclic.Code.pack q t) w := by
  rw [Bool.eq_false_iff,ne_eq,member_iff]
  constructor
  · intro hn
    obtain ⟨r,t,he,hr,⟨ht,hx⟩,_⟩ := (negative q x).mp hn
    have hc := (on_relations q t).mp ht
    have hv := (Cyclic.Code.code_valid q t hr).mpr hc
    rw [Cyclic.Code.code_eq,Cyclic.Code.decideRaw] at hv
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hv
    exact ⟨r,t,he,hr,hc,hx,w,hw,(Cyclic.Code.extract_sound hw).2.2⟩
  · rintro ⟨r,t,_,_,ht,hx,_⟩ hy
    exact hx ((on_relations _ _).mpr ht x hy)

#print axioms algorithms_agree
#print axioms exact_representative
#print axioms dual_certificate
end XG.Lat
