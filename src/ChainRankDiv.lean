import ChainWord

/-!
Division by the first Laurent variable minus one in the integral group
ring of a finite power of the infinite cyclic group. The coefficient of
the remaining variables is retained. An extremal support argument gives
uniqueness, and the difference product rule gives the filtration bound.
-/

namespace XG.Chain.Rank
noncomputable section
open XG.Aug Bar

abbrev U (n : ℕ) := Multiplicative (Word ℤ n)
abbrev R (n : ℕ) := ZR (U n)

def face (n i : ℕ) : U (n+1) →* U n := mulMap (d ℤ n i)
def degen (n i : ℕ) : U n →* U (n+1) := mulMap (s ℤ n i)
def clearG (n : ℕ) : U (n+1) →* U (n+1) := (degen n 0).comp (face n 0)
def K (n : ℕ) := rmap (clearG n)

def first (n : ℕ) (a : ℤ) : U (n+1) := Multiplicative.ofAdd (push a (0 : Word ℤ n))
def z (n : ℕ) : R (n+1) := diff (first n 1)

lemma first_add (n : ℕ) (a b : ℤ) : first n (a+b) = first n a * first n b := by
  apply Multiplicative.toAdd.injective
  change push (a+b) (0 : Word ℤ n) = push a 0 + push b 0
  funext k
  cases k using Fin.cases <;> simp

@[simp] lemma first_zero (n : ℕ) : first n 0 = 1 := by
  have h := first_add n 0 0
  rw [zero_add] at h
  exact (mul_left_cancel (a := first n 0) ((mul_one _).trans h)).symm

lemma first_mul_clear (n : ℕ) (x : U (n+1)) :
    first n (x.toAdd 0) * clearG n x = x :=
  congrArg Multiplicative.ofAdd (push_decompose n x.toAdd)

lemma first_drop (n : ℕ) (a : ℤ) : face n 0 (first n a) = 1 :=
  congrArg Multiplicative.ofAdd (cut_push_zero a (0 : Word ℤ n))

lemma first_face (n i : ℕ) (a : ℤ) : face (n+1) (i+1) (first (n+1) a) = first n a := by
  apply Multiplicative.toAdd.injective
  change cut (n+1) (i+1) (push a (0 : Word ℤ (n+1))) = push a 0
  rw [cut_push, show lead n i (0 : Word ℤ (n+1)) = 0 from map_zero (headMap ℤ _ _),
      show cut n i (0 : Word ℤ (n+1)) = 0 from map_zero (d ℤ _ _), add_zero]

lemma z_kill (n : ℕ) : rmap (face n 0) (z n) = 0 := by
  rw [z, rmap_diff, first_drop, diff_one]

lemma z_face (n i : ℕ) : rmap (face (n+1) (i+1)) (z (n+1)) = z n := by
  rw [z, rmap_diff, first_face, z]

/-- The nonzero support would have no largest first coordinate. -/
lemma z_regular (n : ℕ) {x : R (n+1)} (hx : z n * x = 0) : x = 0 := by
  classical
  rw [z, Aug.diff_eq, sub_mul, one_mul, sub_eq_zero] at hx
  by_contra hn
  have hs : x.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (by
    intro h
    exact hn (MonoidAlgebra.ext (h.trans MonoidAlgebra.coeff_zero.symm)))
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image _ (fun g : U (n+1) => g.toAdd 0) hs
  have hc : x.coeff (first n 1 * u) = x.coeff u := by
    conv_lhs => rw [← hx]
    rw [atom, MonoidAlgebra.coeff_single_mul_mul, one_mul]
  have hmem : first n 1 * u ∈ x.coeff.support := by
    rw [Finsupp.mem_support_iff, hc]
    exact Finsupp.mem_support_iff.mp hu
  have h := hmax _ hmem
  change 1 + u.toAdd 0 ≤ u.toAdd 0 at h
  omega

lemma z_cancel (n : ℕ) {x y : R (n+1)} (h : z n * x = z n * y) : x = y := by
  apply sub_eq_zero.mp
  apply z_regular n
  rw [mul_sub, h, sub_self]

lemma first_div (n : ℕ) (a : ℤ) : z n ∣ diff (first n a) := by
  induction a using Int.induction_on with
  | zero => rw [first_zero, diff_one]; exact dvd_zero _
  | succ a ih =>
    rw [first_add, diff_mul]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
  | pred a ih =>
    have h : diff (first n (-↑a)) =
        MonoidAlgebra.of ℤ _ (first n 1) * diff (first n (-↑a - 1)) + diff (first n 1) := by
      rw [← mul_diff, ← first_add, show (1 : ℤ) + (-↑a - 1) = -↑a by omega]
    have hb := dvd_sub ih (dvd_refl (z n))
    rw [h, show z n = diff (first n 1) from rfl, add_sub_cancel_right] at hb
    let u := MonoidAlgebra.of ℤ (U (n+1))
    have hc := dvd_mul_of_dvd_right hb (u ((first n 1)⁻¹))
    unfold u at hc
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at hc
    exact hc

lemma divisible (n : ℕ) (x : R (n+1)) : z n ∣ x - K n x := by
  induction x using atom_induction with
  | zero => rw [map_zero, sub_zero]; exact dvd_zero _
  | add x y hx hy =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hx hy
  | smul a x hx =>
    obtain ⟨y, hy⟩ := hx
    rw [map_smul, ← smul_sub, hy, ← mul_smul_comm]
    exact dvd_mul_right _ _
  | basis x =>
    have he : atom x - K n (atom x) = diff (first n (x.toAdd 0)) * atom (clearG n x) := by
      rw [Aug.diff_eq, sub_mul, one_mul, ← atom_mul, first_mul_clear, K, rmap_atom]
    rw [he]
    exact dvd_mul_of_dvd_left (first_div n _) _

def D (n : ℕ) : R (n+1) →ₗ[ℤ] R (n+1) where
  toFun x := (divisible n x).choose
  map_add' x y := by
    apply z_cancel n
    rw [mul_add, ← (divisible _ _).choose_spec, ← (divisible _ _).choose_spec,
      ← (divisible _ _).choose_spec, map_add, add_sub_add_comm]
  map_smul' c x := by
    apply z_cancel n
    rw [RingHom.id_apply, mul_smul_comm, ← (divisible _ _).choose_spec,
      ← (divisible _ _).choose_spec, map_smul, smul_sub]

lemma zD (n : ℕ) (x : R (n+1)) : z n * D n x = x - K n x :=
  (divisible n x).choose_spec.symm

lemma D_mul (n : ℕ) (x y : R (n+1)) :
    D n (x * y) = D n x * y + K n x * D n y := by
  apply z_cancel n
  rw [zD, mul_add, ← mul_assoc, zD, mul_left_comm (z n) (K n x), zD,
     map_mul, sub_mul, mul_sub]
  abel

/-- Exact first-coordinate division lowers the total filtration by
at most one, regardless of the number of remaining coordinates. -/
lemma D_mem (n m : ℕ) {x : R (n+1)} (hx : x ∈ fil (U (n+1)) (m+1)) :
    D n x ∈ fil (U (n+1)) m := by
  induction m generalizing x with
  | zero => exact Submodule.mem_top
  | succ m ih =>
    refine fil_succ_induction (C := fun y => D n y ∈ fil (U (n+1)) (m+1)) hx ?_ ?_ ?_ ?_
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a ha; rw [map_smul]; exact Submodule.smul_mem _ _ ha
    · intro a ha b
      rw [D_mul]
      exact Submodule.add_mem _ (fil_mul (ih ha) (diff_mem_fil b))
        (fil_right (fil_map (clearG n) ha) _)

end
end XG.Chain.Rank
