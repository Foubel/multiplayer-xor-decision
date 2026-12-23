import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! Séparation d'un sous-groupe de ℤᵐ par un caractère cyclique fini. -/
namespace XG.Lat

/-- Dans la partie de torsion, une coordonnée non nulle exclut l'exposant
zéro. Dans la partie libre, réduire une coordonnée non nulle modulo sa
valeur absolue plus un suffit. -/
theorem fg_character {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    (x : A) (hx : x ≠ 0) : ∃ r : ℕ, 2 ≤ r ∧ ∃ f : A →+ ZMod r, f x ≠ 0 := by
  obtain ⟨n, ι, _, p, hp, e, ⟨u⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod A
  by_cases h : (u x).1 = 0
  · have h' : ∃ i, (u x).2 i ≠ 0 := by
      by_contra! hz
      exact hx (u.map_eq_zero_iff.mp (Prod.ext h (DFinsupp.ext hz)))
    obtain ⟨i, hi⟩ := h'
    have he : e i ≠ 0 := by
      intro he
      exact hi ((ZMod.subsingleton_iff.mpr (by rw [he, pow_zero])).elim _ _)
    let f : A →+ ZMod (p i ^ e i) :=
      (DFinsupp.evalAddMonoidHom i).comp ((AddMonoidHom.snd _ _).comp u.toAddMonoidHom)
    exact ⟨p i ^ e i, one_lt_pow₀ (hp i).one_lt he, f, hi⟩
  · have h' : ∃ i, (u x).1 i ≠ 0 := by
      by_contra! hz
      exact h (Finsupp.ext hz)
    obtain ⟨i, hi⟩ := h'
    let f : A →+ ℤ :=
      (Finsupp.applyAddHom i).comp ((AddMonoidHom.fst _ _).comp u.toAddMonoidHom)
    have hpos : 0 < (f x).natAbs := Int.natAbs_pos.mpr hi
    let r := (f x).natAbs + 1
    refine ⟨r, Nat.succ_le_succ hpos, (Int.castAddHom (ZMod r)).comp f, ?_⟩
    change (↑(f x) : ZMod r) ≠ 0
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
    exact Nat.not_dvd_of_pos_of_lt hpos (Nat.lt_succ_self _)

/-- Les images des vecteurs de la base canonique donnent les coefficients
de la forme linéaire modulo r. -/
private theorem coordinates {m r : ℕ} (f : (Fin m → ℤ) →+ ZMod r) (y : Fin m → ℤ) :
    ∑ i, y i • f (Pi.single i 1) = f y := by
  simp_rw [← map_zsmul, ← Pi.single_smul', zsmul_eq_mul, Int.cast_id, mul_one]
  rw [← map_sum, Finset.univ_sum_single]

/-- Tout vecteur extérieur à H se détecte par un test cyclique fini sur
les vecteurs entiers. Le module du test peut dépendre de H et de x. -/
theorem separate {m : ℕ} (H : AddSubgroup (Fin m → ℤ)) (x : Fin m → ℤ) (hx : x ∉ H) :
    ∃ r : ℕ, 2 ≤ r ∧ ∃ t : Fin m → ZMod r,
      (∀ y ∈ H, ∑ i, y i • t i = 0) ∧ ∑ i, x i • t i ≠ 0 := by
  let π := QuotientAddGroup.mk' H
  have hn : π x ≠ 0 := mt (QuotientAddGroup.eq_zero_iff x).mp hx
  obtain ⟨r, hr, f, hf⟩ := fg_character _ hn
  refine ⟨r, hr, fun i => (f.comp π) (Pi.single i 1), ?_, ?_⟩
  · intro y hy
    have hy' : π y = 0 := (QuotientAddGroup.eq_zero_iff y).mpr hy
    rw [coordinates, AddMonoidHom.comp_apply, hy', map_zero]
  · rw [coordinates]
    exact hf

#print axioms separate

end XG.Lat
