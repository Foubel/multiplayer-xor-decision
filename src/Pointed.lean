import PointedOrigin
import XorMain

/-!
Le théorème de relèvement et l'égalité des réseaux de Relevement §1.
Un joueur peut ne voir que son origine. Les tailles des alphabets sont
indépendantes et le seuil dépend seulement de k et de la profondeur cible.
-/

namespace XG.Pointed
noncomputable section

/-- Forme avec les générateurs restant après retrait des origines. -/
theorem lifting : Lifts Grid.bound :=
  lifts_of_numbered XG.lifting

/-- Transport de la première conclusion de `XG.certificate`. -/
theorem latticeEquality : LatticeEquality Grid.bound :=
  lattices_of_numbered XG.certificate.1

variable {k : ℕ} {E : Type} {B : Fin k → Type} [Finite E] [∀ i, Finite (B i)]

theorem lift_word (q : Table k E B) (t : ℕ) (ht : 2 ≤ t) (w : FreeGroup E)
    (hw : ∀ i, XG.deep (Grid.bound k t) (read q i w)) :
    ∃ v, XG.deep t v ∧ ∀ i, read q i v = read q i w :=
  lifting.2 q t ht w hw

theorem restore [DecidableEq E] (q : Table k E B) (w : FreeGroup E)
    (hw : deepWord q (Grid.bound k 2) w) :
    ∃ v, XG.deep 2 v ∧ exactWord q (w*v⁻¹) ∧ exponents E (w*v⁻¹) = exponents E w := by
  obtain ⟨v,hv,he⟩ := lift_word q 2 le_rfl w hw
  refine ⟨v,hv,fun i => ?_,?_⟩
  · rw [map_mul, map_inv, he, mul_inv_cancel]
  · rw [map_mul, map_inv, delta2_zero _ ((delta_deep (by decide : 0 < 2)).mpr hv),
      inv_one, mul_one]

/-- Le morphisme simultané des lectures dans leur produit. -/
def allReads (q : Table k E B) : FreeGroup E →* ∀ i, FreeGroup (B i) where
  toFun w i := read q i w
  map_one' := funext fun i => map_one (read q i)
  map_mul' x y := funext fun i => map_mul (read q i) x y

/-- La profondeur obtenue dans l'image est intrinsèque à cette image. -/
theorem image_depth (q : Table k E B) (t : ℕ) (ht : 2 ≤ t) (z : (allReads q).range)
    (hz : ∀ i, XG.deep (Grid.bound k t) (z.val i)) : XG.deep t z := by
  obtain ⟨w, hw⟩ := z.property
  have d : deepWord q (Grid.bound k t) w := by
    intro i
    change XG.deep _ (allReads q w i)
    rw [hw]
    exact hz i
  obtain ⟨v, hv, he⟩ := lift_word q t ht w d
  have e : (allReads q).rangeRestrict v = z :=
    Subtype.ext ((show allReads q v = allReads q w from funext he).trans hw)
  rw [← e]
  exact deep_map _ hv

theorem image_le (q : Table k E B) (t : ℕ) (ht : 2 ≤ t) :
    (allReads q).range ⊓ delta (∀ i, FreeGroup (B i)) (Grid.bound k t) ≤
      (delta (allReads q).range t).map (allReads q).range.subtype := by
  intro z hz
  have ht' : 0 < t := by omega
  have hb : 0 < Grid.bound k t := ht'.trans_le (lifting.1 k t ht)
  refine ⟨⟨z, hz.1⟩, (delta_deep ht').mpr (image_depth q t ht _ ?_), rfl⟩
  intro i
  let f : (∀ j, FreeGroup (B j)) →* FreeGroup (B i) :=
    ⟨⟨fun x => x i, rfl⟩, fun _ _ => rfl⟩
  exact (delta_deep hb).mp (delta_map f hz.2)

variable (o : E) (p : ∀ i, E → B i)

/-- Forme avec une véritable colonne d'origine o et des alphabets
pointés en pᵢ(o). -/
theorem lifting_at (t : ℕ) (ht : 2 ≤ t) (x : FreeGroup (Away o))
    (hx : ∀ i, XG.deep (Grid.bound k t) (readAt o p i x)) :
    ∃ v, XG.deep t v ∧ ∀ i, readAt o p i v = readAt o p i x :=
  lift_word (reduced o p) t ht x hx

theorem lattice_at [DecidableEq E] :
    lattice (fun w => ∀ i, readAt o p i w = 1) =
      lattice (fun w => ∀ i, XG.deep (Grid.bound k 2) (readAt o p i w)) :=
  latticeEquality (reduced o p)

/-- Critère pour un vecteur d'exposants arbitraire fixé. -/
theorem counts_iff [DecidableEq E] (z : Away o → ℤ) :
    (∃ w, (∀ i, readAt o p i w = 1) ∧ (exponents (Away o) w).toAdd = z) ↔
      ∃ w, (∀ i, XG.deep (Grid.bound k 2) (readAt o p i w)) ∧
        (exponents (Away o) w).toAdd = z :=
  Set.ext_iff.mp (lattice_at o p) z

theorem restore_at [DecidableEq E] (x : FreeGroup (Away o))
    (hx : ∀ i, XG.deep (Grid.bound k 2) (readAt o p i x)) :
    ∃ v, XG.deep 2 v ∧ (∀ i, readAt o p i (x*v⁻¹) = 1) ∧
      exponents (Away o) (x*v⁻¹) = exponents (Away o) x :=
  restore (reduced o p) x hx

end
end XG.Pointed

