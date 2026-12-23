import TruncFinite
import AugFox
import Mathlib.Data.ZMod.Basic

/-!
Codage des classes de congruence par des coefficients entiers réduits
modulo b. La famille de mots choisie doit seulement engendrer le tronqué.
La somme des coefficients vaut un, ce qui économise une coordonnée.
-/
namespace XG.Size
open Aug FinDet
variable {G J : Type} [Group G] [Fintype J] {s b : ℕ}

theorem atom_coeffs (w : J → G) (x : G)
    (hx : atom x ∈ Submodule.span ℤ (Set.range fun j => atom (w j)) ⊔ fil G (s+1)) :
    ∃ c : J → ℤ, (∑ j, c j) = 1 ∧
      atom x - (∑ j, c j • atom (w j)) ∈ fil G (s+1) := by
  obtain ⟨a,ha,z,hz,e⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ha
  have H := congrArg (eps G) e
  have h0 := eps_zero (fil_anti (by omega : 1 ≤ s+1) hz)
  refine ⟨c,?_,?_⟩
  · simp only [map_add,map_sum,map_smul,h0,add_zero,eps_atom] at H
    simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using H
  · rwa [← e,add_sub_cancel_left]

theorem fil_le_modI : fil G s ≤ modI G s b := by
  intro z hz
  exact ⟨0,by simpa using hz⟩

theorem same_residues (w : J → G) {c d : J → ℤ}
    (h : ∀ j, (c j : ZMod b) = (d j : ZMod b)) :
    (∑ j, d j • atom (w j)) - (∑ j, c j • atom (w j)) ∈ modI G s b := by
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro j _
  obtain ⟨a,ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h j)
  refine ⟨a • atom (w j), ?_⟩
  rw [← sub_smul,ha,mul_smul,natCast_zsmul,sub_self]
  exact Submodule.zero_mem _

theorem same_class {x y : G} (h : atom y - atom x ∈ modI G s b) :
    (QuotientGroup.mk' (cong G s b)) x = (QuotientGroup.mk' (cong G s b)) y := by
  apply QuotientGroup.eq.mpr
  change diff (x⁻¹*y) ∈ modI G s b
  have H := mod_left (atom x⁻¹) h
  rwa [mul_sub,← atom_mul,← atom_mul,inv_mul_cancel,atom_one,← Aug.diff_eq] at H

/-- Une famille génératrice additive suffit, sans hypothèse d'indépendance. -/
theorem cover_code (w : J → G)
    (hw : ∀ x : G, atom x ∈ Submodule.span ℤ (Set.range fun j => atom (w j)) ⊔ fil G (s+1))
    (b : ℕ) :
    ∃ f : (G ⧸ cong G (s+1) b) → J → ZMod b, Function.Injective f ∧
      ∀ x, (∑ j, f x j) = 1 := by
  let K := cong G (s+1) b
  let a := Function.surjInv (QuotientGroup.mk'_surjective K)
  have ha (x) : (QuotientGroup.mk' K) (a x) = x :=
    Function.surjInv_eq (QuotientGroup.mk'_surjective K) x
  choose c hs hc using (fun x => atom_coeffs w (a x) (hw _))
  refine ⟨fun x j => (c x j : ZMod b),?_,?_⟩
  · intro x y he
    have H := (modI G (s+1) b).sub_mem (fil_le_modI (hc y)) (fil_le_modI (hc x))
    rw [sub_sub_sub_comm] at H
    have H' := (modI G (s+1) b).add_mem H
      (same_residues (b := b) w (c := c x) (d := c y) (congrFun he))
    rw [sub_add_cancel] at H'
    exact (ha x).symm.trans ((same_class H').trans (ha y))
  · intro x
    rw [← Int.cast_sum, hs, Int.cast_one]

theorem drop_injective {Y : Type} (f : Y → J → ZMod b)
    (hf : Function.Injective f) (hs : ∀ x, (∑ j, f x j) = 1) (j₀ : J) :
    Function.Injective (fun y (j : {j : J // ¬j = j₀}) => f y j.val) := by
  classical
  intro x y he
  apply hf
  funext j
  by_cases h : j = j₀
  · subst j
    have H := (hs x).trans (hs y).symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀),
        ← Finset.sum_erase_add _ (f y) (Finset.mem_univ j₀)] at H
    have E : ∑ i ∈ Finset.univ.erase j₀, f x i = ∑ i ∈ Finset.univ.erase j₀, f y i :=
      Finset.sum_congr rfl fun i hi => congrFun he ⟨i,(Finset.mem_erase.mp hi).1⟩
    rw [E] at H
    exact add_left_cancel H
  · exact congrFun he ⟨j,h⟩

theorem card_cong_cover (w : J → G)
    (hw : ∀ x : G, atom x ∈ Submodule.span ℤ (Set.range fun j => atom (w j)) ⊔ fil G (s+1))
    (j₀ : J) (hb : 0 < b) :
    Nat.card (G ⧸ cong G (s+1) b) ≤ b ^ (Fintype.card J - 1) := by
  classical
  let _ : NeZero b := ⟨hb.ne'⟩
  obtain ⟨f,hf,hs⟩ := cover_code w hw b
  refine (Nat.card_le_card_of_injective _ (drop_injective f hf hs j₀)).trans_eq ?_
  rw [Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,Fintype.card_subtype_eq]

#print axioms card_cong_cover
end XG.Size
