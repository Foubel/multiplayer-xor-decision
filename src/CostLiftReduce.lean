import CostLiftHeads

/-!
Les domaines intermédiaires autorisent un ensemble fini de coordonnées
non nulles. En retirant la puissance d'un mot qui relève un vecteur de
base, on annule exactement une coordonnée.
-/

namespace XG.RatPoly.Lift
noncomputable section
open XG.Aug XG.FinDet RightDiff

variable {k m n : ℕ} (q : Table k m n) (j : ℕ)

def headsHom : stage q j →* Multiplicative (Heads k n j) where
  toFun w := Multiplicative.ofAdd (lead q j w.val)
  map_one' := congrArg Multiplicative.ofAdd (lead_one q j)
  map_mul' w y := congrArg Multiplicative.ofAdd (lead_mul q j w.property y.val)

theorem lead_zpow {w : Words m} (hw : w ∈ stage q j) (a : ℤ) :
    lead q j (w ^ a) = a • lead q j w := by
  have e := congrArg Multiplicative.toAdd (map_zpow (headsHom q j) ⟨w,hw⟩ a)
  rw [toAdd_zpow] at e
  exact e

theorem vec_adjust {w y : Words m} (hw : w ∈ stage q j) (hy : y ∈ stage q j)
    (a : ℤ) (hv : w * y⁻¹ ^ a ∈ stage q j) :
    vec q j (w * y⁻¹ ^ a) hv = vec q j w hw - a • vec q j y hy := by
  apply Subtype.ext
  change lead q j (w * y⁻¹ ^ a) = lead q j w - a • lead q j y
  rw [lead_mul q j hw, lead_zpow q j ((stage q j).inv_mem hy), lead_neg q j hy,
    smul_neg, sub_eq_add_neg]

variable {q j} {I : Type} (b : Module.Basis I ℤ (Layers q j))

def face (S : Finset I) (w : Words m) : Prop :=
  ∃ hw : w ∈ stage q j, ∀ i, i ∉ S → b.coord i (vec q j w hw) = 0

theorem face_empty {w : Words m} (h : face b ∅ w) : w ∈ stage q (j+1) := by
  obtain ⟨hw,h⟩ := h
  have e : vec q j w hw = 0 := by
    apply b.ext_elem
    intro i
    rw [map_zero, Finsupp.zero_apply]
    exact h i (by simp)
  exact (lead_ker q j w).mp (congrArg Subtype.val e)

theorem face_univ [Fintype I] {w : Words m} (hw : w ∈ stage q j) :
    face b Finset.univ w :=
  ⟨hw, by simp⟩

theorem basis_word (i : I) : ∃ (y : Words m) (hy : y ∈ stage q j), vec q j y hy = b i := by
  obtain ⟨y,hy,he⟩ := (show (b i).val ∈ leadRange q j from (b i).property)
  exact ⟨y,hy,Subtype.ext he⟩

theorem face_remove [DecidableEq I] {S : Finset I} {i : I}
    {y : Words m} (hy : y ∈ stage q j) (ey : vec q j y hy = b i)
    {w : Words m} (hw : w ∈ stage q j)
    (hw' : ∀ r, r ∉ insert i S → b.coord r (vec q j w hw) = 0) :
    face b S (w * y⁻¹ ^ (b.coord i (vec q j w hw))) := by
  refine ⟨(stage q j).mul_mem hw ((stage q j).zpow_mem ((stage q j).inv_mem hy) _), ?_⟩
  intro r hr
  rw [vec_adjust q j hw hy, ey, map_sub, map_smul, b.coord_apply r (b i), b.repr_self]
  by_cases h : r = i
  · subst r
    simp
  · have ez := hw' r (by simp [h,hr])
    simp [Finsupp.single_eq_of_ne h, ez]

end
end XG.RatPoly.Lift

