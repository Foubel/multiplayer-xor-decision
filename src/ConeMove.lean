import ConePassage

/-! Transport simultané des représentants, avec passage multiplié à gauche.
Le terme qui relève la profondeur est exactement C(g⁻¹)g. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} [NeZero k] {q : Table k m n} {U V S M : Finset (Fin k)} {r b t : ℕ}
variable {v : Vertices k m} {α σ β : Board q} {P : Movie q} {C : Correction q M t}

theorem Passage.outside (p : Passage S b v σ P) (a : Aux v α)
    (sk : Skeleton r b v σ) (e : S.card = r) (hs : 3 ≤ S.card)
    (ext : Extended C r (residue α σ) β) (out : ¬S ⊆ M) (d : t ≤ b) :
    ∃ Q, Passage S t v (modify β σ) Q ∧ endpoint Q = endpoint P := by
  have req : Need M r S :=
    ⟨Finset.card_pos.mp (by omega),e.le,fun h => (out h).elim⟩
  let H := contract q (anchor S) (β S)
  have lh : H ∈ level q S (Fin k × Bool) t :=
    pull_level _ (level_anti (Nat.le_succ _) (ext.lv S req))
  have hi : sectionAt q true H = 1 :=
    contract_high (ext.vertex sk a req (by omega) (anchor_mem hs))
  let Q : Movie q := fun U => H * P U
  refine ⟨Q,⟨?_,?_,?_⟩,?_⟩
  · intro U hu
    exact Subgroup.mul_mem _ lh (level_anti d (p.lv U hu))
  · intro U V hu hv sub
    exact (Agree.refl H).mul (p.coh hu hv sub)
  · intro U hu
    have low : sectionAt q false H = β S := contract_low _ _ _
    unfold Q modify
    rw [map_mul, low, centered, mul_assoc]
    exact (ext.coh (hu.small e).need req hu.2.1).symm.mul (p.low U hu)
  · funext U
    unfold endpoint Q
    rw [map_mul,hi,one_mul]

def difference (v : Vertices k m) (α : Board q) (S : Finset (Fin k)) (P : Movie q) :
    Movie q := fun U => contract q (anchor S) (centered v (anchor S) (α S)) * (P U)⁻¹

theorem Passage.diff_coh (p : Passage S b v σ P) (α : Board q) :
    Coherent Prod.fst (Face S) (difference v α S P) := by
  intro U V hu hv sub
  exact (Agree.refl _).mul (p.coh hu hv sub).inv

theorem Passage.diff_low (p : Passage S b v σ P) (a : Aux v α) (hu : Face S U) :
    Agree (Over U) (sectionAt q false (difference v α S P U)) (residue α σ U) := by
  have hn := hu.1.mono hu.2.1
  unfold difference
  rw [map_mul, map_inv, contract_low, ← centered_cancel (v := v) (anchor S)]
  exact ((a.coh hu.1 hn hu.2.1).symm.mul (Agree.refl _)).mul (p.low U hu).inv

theorem diff_high (a : Aux v α) (S : Finset (Fin k)) (hs : 3 ≤ S.card)
    (P : Movie q) (U) : sectionAt q true (difference v α S P U) = (endpoint P U)⁻¹ := by
  have hn := Finset.card_pos.mp (show 0 < S.card by omega)
  have he := centered_vertex (v := v) (a.atV S hn (anchor S) (anchor_mem hs))
  unfold difference
  rw [map_mul,map_inv,contract_high he,one_mul]
  rfl

theorem Passage.diff_ker (p : Passage S b v σ P) (a : Aux v α)
    (sk : Skeleton r b v σ) (e : S.card = r) (hu : Face S U) :
    difference v α S P U ∈ K q S (Fin k × Bool) := by
  have ax : difference v α S P U ∈ axis q S (Fin k × Bool) :=
    Subgroup.mul_mem _ (pull_axis _ (centered_axis v _ (a.ax S (hu.1.mono hu.2.1))))
      (Subgroup.inv_mem _ (p.lv U hu).1)
  obtain ⟨i,hi⟩ := hu.1
  apply A_of_eval ax (Finset.Subset.refl _) (fun _ => (i,false))
  change proj q S (vertex q (i,false) (difference v α S P U)) = 1
  rw [← section_vertex, (p.diff_low a hu).at_point hi, residue, map_mul, map_inv,
      a.atV U hu.1 i hi,sk.atV U (hu.small e) i hi,mul_inv_cancel,map_one]

theorem Passage.inside (p : Passage S b v σ P) (a : Aux v α)
    (sk : Skeleton r b v σ) (e : S.card = r) (hs : 3 ≤ S.card)
    (ext : Extended C r (residue α σ) β) (inc : S ⊆ M) (d : t ≤ b) :
    ∃ Q, Passage S t v (modify β σ) Q ∧
      ∀ U, Face S U → endpoint Q U = C.C start (endpoint P U)⁻¹ * endpoint P U := by
  let D := difference v α S P
  let Q : Movie q := fun U => C.C start (D U) * P U
  have sm (U) (hu : Face S U) : D U ∈ A q S M (Fin k × Bool) :=
    K_A inc (p.diff_ker a sk e hu)
  have mm (U) (hu : Face S U) : D U ∈ A q M M (Fin k × Bool) :=
    A_mono inc (Finset.Subset.refl _) (sm U hu)
  refine ⟨Q,⟨?_,?_,?_⟩,?_⟩
  · intro U hu
    have lv : C.C start (D U) ∈ level q S (Fin k × Bool) (t+1) :=
      ⟨C.axes_start inc (sm U hu), C.weight _ _ (mm U hu)⟩
    exact Subgroup.mul_mem _ (level_anti (Nat.le_succ _) lv) (level_anti d (p.lv U hu))
  · intro U V hu hv sub
    exact ((p.diff_coh α hu hv sub).apply_C C (mm U hu) (mm V hv)
      (t := start) (u := start) (fun _ _ _ => rfl)).mul (p.coh hu hv sub)
  · intro U hu
    have sub := Finset.Subset.trans hu.2.1 inc
    have hδ := A_mono sub sub ((sk.residual a).ker U (hu.small e))
    unfold Q modify
    rw [map_mul, centered, mul_assoc, ext.inside U (hu.small e).need sub]
    unfold sectionAt
    rw [C.pull_start _ (mm U hu)]
    exact ((p.diff_low a hu).apply_C C (pull_A _ (mm U hu)) hδ
      (t := start) (u := start) (fun _ _ _ => rfl)).mul (p.low U hu)
  · intro U hu
    unfold endpoint Q sectionAt
    rw [map_mul,C.pull_start _ (mm U hu)]
    exact congrArg (fun z => C.C start z * endpoint P U) (diff_high a S hs P U)

end
end XG.Grid
