import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.SetTheory.Cardinal.Order

/-!
Subgroups of free abelian groups in arbitrary rank.

Well-order the ambient basis.  At each index choose an element whose
leading coordinate generates the ideal of possible leading coordinates.
The nonzero choices are independent by their distinct leading indices,
and span by well-founded descent of the largest index in a finite support.
-/

namespace XG

open Submodule.IsPrincipal

private theorem free_of_finsupp {M ι : Type} [AddCommGroup M]
    [LinearOrder ι] [WellFoundedLT ι] (u : M →ₗ[ℤ] (ι →₀ ℤ))
    (hu : Function.Injective u) : Module.Free ℤ M := by
  classical
  let c (i : ι) : M →ₗ[ℤ] ℤ := (Finsupp.lapply i).comp u
  let F (i : ι) : Submodule ℤ M :=
    { carrier := {x | ∀ j, i < j → c j x = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun {x y} hx hy j h => by rw [map_add, hx j h, hy j h, add_zero]
      smul_mem' := fun r x hx j h => by rw [map_smul, hx j h, smul_zero] }
  let D (i : ι) : Submodule ℤ ℤ := (F i).map (c i)
  have ex (i : ι) : ∃ v : M, v ∈ F i ∧ c i v = generator (D i) :=
    generator_mem (D i)
  choose v hv hc using ex
  let J := {i : ι // c i (v i) ≠ 0}
  let w (i : J) : M := v i.val
  have ind : LinearIndependent ℤ w := by
    rw [linearIndependent_iff']
    intro s g he a ha
    by_contra hn
    let t := s.filter (fun i => g i ≠ 0)
    have ht : t.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hn⟩⟩
    let i := t.max' ht
    have hi : i ∈ t := t.max'_mem ht
    have hsum : ∑ j ∈ s, c i.val (g j • w j) = 0 := by
      rw [← map_sum, he, map_zero]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_filter.mp hi).1] at hsum
    · rw [map_smul, smul_eq_mul] at hsum
      exact mul_ne_zero (Finset.mem_filter.mp hi).2 i.property hsum
    · intro j hj hji
      by_cases hg : g j = 0
      · rw [hg, zero_smul, map_zero]
      have hlt : j < i := lt_of_le_of_ne (t.le_max' j (Finset.mem_filter.mpr ⟨hj, hg⟩)) hji
      have hz : c i.val (w j) = 0 := hv j.val _ hlt
      rw [map_smul, hz, smul_zero]
  let S := Submodule.span ℤ (Set.range w)
  have lead (x : M) (hx : x ≠ 0) : ∃ i : ι, x ∈ F i ∧ c i x ≠ 0 := by
    have h : (u x).support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
      intro h
      exact hx (hu (h.trans (map_zero u).symm)))
    refine ⟨_, ?_, Finsupp.mem_support_iff.mp ((u x).support.max'_mem h)⟩
    intro j hj
    by_contra hn
    exact (not_le_of_gt hj) ((u x).support.le_max' j (Finsupp.mem_support_iff.mpr hn))
  have span (i : ι) : ∀ x ∈ F i, c i x ≠ 0 → x ∈ S := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro x hx hn
      have hd : c i x ∈ D i := ⟨x, hx, rfl⟩
      obtain ⟨r, hr⟩ := (mem_iff_eq_smul_generator _).mp hd
      rw [← hc] at hr
      have hi : c i (v i) ≠ 0 := fun h => hn (by rw [hr, h, smul_zero])
      have hw : v i ∈ S := Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      let y := x - r • v i
      have hy : y ∈ F i := (F i).sub_mem hx ((F i).smul_mem _ (hv i))
      have hc0 : c i y = 0 := by rw [show y = _ from rfl, map_sub, map_smul, hr, sub_self]
      have hy' : y ∈ S := by
        by_cases h : y = 0
        · rw [h]
          exact S.zero_mem
        obtain ⟨j, hj, hj'⟩ := lead y h
        have hji : j < i := by
          rcases lt_trichotomy j i with hl | rfl | hg
          · exact hl
          · exact False.elim (hj' hc0)
          · exact False.elim (hj' (hy _ hg))
        exact ih j hji _ hj hj'
      simpa only [y, sub_add_cancel] using S.add_mem hy' (S.smul_mem r hw)
  apply Module.Free.of_basis (Module.Basis.mk ind _)
  intro x _
  by_cases hx : x = 0
  · rw [hx]
    exact S.zero_mem
  obtain ⟨i, hi, h⟩ := lead x hx
  exact span i x hi h

/-- An abelian group admitting an injection into a free abelian group is free.
There is no finiteness hypothesis on the ambient basis. -/
theorem free_of_injective {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ N] (f : M →ₗ[ℤ] N) (hf : Function.Injective f) : Module.Free ℤ M := by
  let b := Module.Free.chooseBasis ℤ N
  obtain ⟨_, _⟩ := exists_wellFoundedLT (Module.Free.ChooseBasisIndex ℤ N)
  exact free_of_finsupp (b.repr.toLinearMap.comp f) (b.repr.injective.comp hf)

end XG
