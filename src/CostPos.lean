import CostFeature
import CostGram

/-! No inverse letters are needed in the matrix. Modulo the (d+1)-st
power of the augmentation ideal, the integral group ring is generated
as an abelian group by positive words of length at most d. -/
namespace XG.RatPoly
noncomputable section
open RightDiff Aug
variable {m n k s : ℕ}

def wordSpan (m d : ℕ) : Submodule ℤ (ZR (FreeGroup (Fin m))) :=
  Submodule.span ℤ (Set.range fun j : Fin (words m d).length =>
    atom (rpos ((words m d).get j)))

theorem word_atom {d : ℕ} (u : List (Fin m)) (hu : u.length ≤ d) :
    atom (rpos u) ∈ wordSpan m d := by
  obtain ⟨a,ha⟩ := List.mem_iff_get.mp (words_mem.mpr hu)
  exact Submodule.subset_span ⟨a, by dsimp only; rw [ha]⟩

theorem word_cover (m d : ℕ) (x : ZR (FreeGroup (Fin m))) :
    x ∈ wordSpan m d ⊔ fil (FreeGroup (Fin m)) (d+1) := by
  induction d generalizing x with
  | zero =>
    let P := wordSpan m 0 ⊔ fil (FreeGroup (Fin m)) 1
    have one : (1 : ZR (FreeGroup (Fin m))) ∈ P :=
      (le_sup_left : wordSpan m 0 ≤ P) (by simpa using (word_atom (m := m) (d := 0) [] (le_refl 0)))
    refine atom_induction (C := fun z => z ∈ P) x P.zero_mem
      (fun _ _ => P.add_mem) (fun c _ => P.smul_mem c) ?_
    intro g
    have hg : diff g ∈ P := (le_sup_right : fil _ 1 ≤ P) (diff_mem_fil g)
    rw [Aug.diff_eq] at hg
    simpa using P.add_mem hg one
  | succ d ih =>
    let P := wordSpan m (d+1) ⊔ fil (FreeGroup (Fin m)) (d+1+1)
    have mem (u : List (Fin m)) (hu : u.length ≤ d+1) : atom (rpos u) ∈ P :=
      (le_sup_left : wordSpan m (d+1) ≤ P) (word_atom u hu)
    have one : (1 : ZR (FreeGroup (Fin m))) ∈ P :=
      by simpa using mem [] (Nat.zero_le _)
    have all (g : FreeGroup (Fin m)) (z : ZR (FreeGroup (Fin m))) : z * diff g ∈ P := by
      induction g using FreeGroup.induction_on generalizing z with
      | one => simp
      | of i =>
        obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (ih z)
        rw [← e,add_mul]
        apply P.add_mem
        · obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ha
          rw [Finset.sum_mul]
          apply Submodule.sum_mem
          intro j _
          let u := (words m d).get j
          have hu : u.length ≤ d := words_mem.mp (List.get_mem _ _)
          rw [smul_mul_assoc,atom_diff,← rpos_cons]
          exact P.smul_mem _ (P.sub_mem (mem (i::u) (Nat.succ_le_succ hu))
            (mem u (Nat.le_succ_of_le hu)))
        · exact (le_sup_right : fil _ (d+1+1) ≤ P) (fil_mul hb (diff_mem_fil _))
      | inv_of i hi =>
        have e := (mul_diff (FreeGroup.of i)⁻¹ (FreeGroup.of i)).symm
        rw [inv_mul_cancel,diff_one] at e
        rw [eq_neg_of_add_eq_zero_right e,mul_neg,← mul_assoc]
        exact P.neg_mem (hi _)
      | mul x y hx hy =>
        rw [mul_diff, mul_add,← mul_assoc]
        exact P.add_mem (hy _) (hx _)
    refine atom_induction (C := fun z => z ∈ P) x P.zero_mem
      (fun _ _ => P.add_mem) (fun c _ => P.smul_mem c) ?_
    intro g
    have hg := all g 1
    rw [one_mul,Aug.diff_eq] at hg
    simpa using P.add_mem hg one

/-- A common set of integer coefficients works simultaneously for every
polynomial of degree at most the column depth, with arbitrary ring as target. -/
theorem word_interpolate (k s : ℕ) (g : FreeGroup (Fin m)) :
    ∃ x : Ind k m s → ℤ, ∀ {R : Type} [Ring R] (f : FreeGroup (Fin m) → R),
      Van (colDepth k s+1) f →
        (∑ j, x j • f (rpos ((cols k m s).get j))) = f g - f 1 := by
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp (word_cover m (colDepth k s) (diff g))
  obtain ⟨x,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp ha
  refine ⟨x,?_⟩
  intro R _ f hf
  have E := congrArg (extend f) e
  rw [map_add, (van_iff _ _).mp hf b hb, add_zero, map_sum,
    Aug.diff_eq, ← atom_one,map_sub,extend_atom,extend_atom] at E
  simp only [map_smul,extend_atom] at E
  exact E

theorem valid_of_test (q : Table k m n) (t : Targets m) (h : Test q t s) :
    Valid q t := by
  intro w hw
  obtain ⟨x,hx⟩ := word_interpolate k s w
  have hfit : Fits q s x := by
    intro u
    have H := hx (featurePoly q u) (weaken (featurePoly_van q u))
    have equal : featurePoly q u w = featurePoly q u 1 := by
      unfold exactWord at hw
      simp only [featurePoly,hw,map_one]
    rw [equal,sub_self] at H
    simpa only [featurePoly_pos,zsmul_eq_mul,Int.cast_id] using H
  have hbit := h x ((gram_iff q s x).mpr hfit)
  have he := hx (fun g => (score t g).toAdd) (van_of_le (score_van t)
    (by unfold colDepth; omega))
  simp only [score_rpos, zsmul_eq_mul, map_one, toAdd_one, sub_zero] at he
  unfold labels at hbit
  rw [hbit] at he
  exact Multiplicative.toAdd.injective he.symm

end
end XG.RatPoly
