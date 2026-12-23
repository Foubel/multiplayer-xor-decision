import LiftBookGroupPR

/-! Equivalence between checked multiplication tables and finite groups.
Only the entries read at indices below the declared order matter. -/
namespace XG.LiftRun.Book

theorem assemble (b : RawGroup) (hb : Laws b) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (σ : G → ℕ), Rep b σ := by
  -- A subtype avoids inheriting the standard arithmetic operations on Fin.
  let E := {i : ℕ // i < order b}
  let f : E → Fin (order b) := fun i => ⟨i.val,i.property⟩
  let : Finite E := Finite.of_injective f fun _ _ h => Subtype.ext (congrArg Fin.val h)
  let : Group E := {
    one := ⟨unit b,hb.1⟩
    inv x := ⟨inv b x.val,(hb.2 x.val x.property).1⟩
    mul x y := ⟨mul b x.val y.val,((hb.2 x.val x.property).2.2.2.2 y.val y.property).1⟩
    mul_assoc x y z := Subtype.ext (((hb.2 x.val x.property).2.2.2.2 y.val y.property).2 z.val z.property)
    one_mul x := Subtype.ext (hb.2 x.val x.property).2.1
    mul_one x := Subtype.ext (hb.2 x.val x.property).2.2.1
    inv_mul_cancel x := Subtype.ext (hb.2 x.val x.property).2.2.2.1 }
  exact ⟨E,inferInstance,inferInstance,Subtype.val,
    Subtype.val_injective,fun x => x.property,fun i hi => ⟨⟨i,hi⟩,rfl⟩,rfl,fun _ => rfl,fun _ _ => rfl⟩

private theorem laws_of_rep {b : RawGroup} {G : Type} [Group G] {σ : G → ℕ}
    (h : Rep b σ) : Laws b := by
  refine ⟨h.one ▸ h.lt 1,?_⟩
  intro i hi
  obtain ⟨x,rfl⟩ := h.surj i hi
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [← h.inverse]
    exact h.lt _
  · rw [← h.one,← h.product,one_mul]
  · rw [← h.one,← h.product,mul_one]
  · rw [← h.inverse,← h.product,inv_mul_cancel,h.one]
  intro j hj
  obtain ⟨y,rfl⟩ := h.surj j hj
  refine ⟨?_,?_⟩
  · rw [← h.product]
    exact h.lt _
  intro k hk
  obtain ⟨z,rfl⟩ := h.surj k hk
  simp only [← h.product,mul_assoc]

theorem encode (G : Type) [Group G] [Finite G] :
    ∃ (b : RawGroup) (σ : G → ℕ), Laws b ∧ Rep b σ := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin G
  let σ (x : G) := (e x).val
  let b : RawGroup := (n,σ 1,List.ofFn (fun i => σ ((e.symm i)⁻¹)),
    List.ofFn (fun i => List.ofFn (fun j => σ (e.symm i * e.symm j))))
  have h : Rep b σ := {
    inj := Fin.val_injective.comp e.injective
    lt x := (e x).isLt
    surj i hi := ⟨e.symm ⟨i,hi⟩,congrArg Fin.val (e.apply_symm_apply ⟨i,hi⟩)⟩
    one := rfl
    inverse x := by simp only [inv,b,σ,Wire.get_ofFn,Equiv.symm_apply_apply]
    product x y := by simp only [mul,b,σ,Wire.get_ofFn,Equiv.symm_apply_apply] }
  exact ⟨b,σ,laws_of_rep h,h⟩

#print axioms assemble
#print axioms encode
end XG.LiftRun.Book
