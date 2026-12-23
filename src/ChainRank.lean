import ChainRankDiv

/-!
A direct contraction on the full, unnormalised bar in rank one. The
first term of the homotopy is the zeroth degeneracy. This takes care
of all units in the leading slot and avoids a separate normalisation
argument.
-/

namespace XG.Chain.Rank
noncomputable section
open XG.Aug Bar

def F (n i : ℕ) : R (n+1) →ₗ[ℤ] R n := (rmap (face n i)).toLinearMap
def S (n : ℕ) : R n →ₗ[ℤ] R (n+1) := (rmap (degen n 0)).toLinearMap

lemma F_mul (n i : ℕ) (x y : R (n+1)) :
    F n i (x*y) = F n i x * F n i y := map_mul (rmap (face n i)) _ _

lemma FF (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ n+1) (x : R (n+2)) :
    F n i (F (n+1) (j+1) x) = F n j (F (n+1) i x) :=
  (bar ℤ).mul.algebra.dd n i j hij hj x

lemma FS0 (n : ℕ) (x : R n) : F n 0 (S n x) = x :=
  (bar ℤ).mul.algebra.id0 n 0 (Nat.zero_le _) x

lemma FS1 (n : ℕ) (x : R n) : F n 1 (S n x) = x :=
  (bar ℤ).mul.algebra.id1 n 0 (Nat.zero_le _) x

lemma FS (n i : ℕ) (hi : 0 < i) (h : i ≤ n+1) (x : R (n+1)) :
    F (n+1) (i+1) (S (n+1) x) = S n (F n i x) :=
  (bar ℤ).mul.algebra.gt n i 0 hi h x

lemma K_eq (n : ℕ) (x : R (n+1)) : K n x = S n (F n 0 x) :=
  (rmap_comp_apply (face n 0) (degen n 0) x).symm

lemma DF1 (n : ℕ) (x : R (n+2)) :
    F (n+1) 1 (D (n+1) x) = D n (F (n+1) 1 x - F (n+1) 0 x) := by
  apply z_cancel n
  have hz : F (n+1) 1 (z (n+1)) = z n := z_face n 0
  rw [← hz, ← F_mul, zD, hz, zD, map_sub, K_eq (n+1), FS1, K_eq, map_sub,
      FF n 0 0 (by omega) (by omega), sub_self, map_zero, sub_zero]

lemma DF (n i : ℕ) (hi : 0 < i) (hi' : i ≤ n+1) (x : R (n+2)) :
    F (n+1) (i+1) (D (n+1) x) = D n (F (n+1) (i+1) x) := by
  apply z_cancel n
  have hz : F (n+1) (i+1) (z (n+1)) = z n := z_face n i
  rw [← hz, ← F_mul, zD, hz, zD, map_sub, K_eq (n+1), FS n i hi hi',
      K_eq, FF n 0 i (by omega) hi']

/-- The extra slot contributes the factor lost by division. -/
def H (n : ℕ) : R (n+1) →ₗ[ℤ] R (n+2) :=
  S (n+1) - (LinearMap.mulLeft ℤ (z (n+1))).comp ((S (n+1)).comp (D n))

lemma H_apply (n : ℕ) (x : R (n+1)) :
    H n x = S (n+1) x - z (n+1) * S (n+1) (D n x) := rfl

lemma H_mem (n m : ℕ) {x : R (n+1)} (hx : x ∈ fil (U (n+1)) (m+1)) :
    H n x ∈ fil (U (n+2)) (m+1) := by
  rw [H_apply]
  apply Submodule.sub_mem _ (fil_map (degen (n+1) 0) hx)
  rw [Nat.add_comm m 1]
  exact fil_mul (diff_mem_fil _) (fil_map (degen (n+1) 0) (D_mem n m hx))

lemma FH0 (n : ℕ) (x : R (n+1)) : F (n+1) 0 (H n x) = x := by
  have hz : F (n+1) 0 (z (n+1)) = 0 := z_kill _
  rw [H_apply, map_sub, FS0, F_mul, hz, zero_mul, sub_zero]

lemma FH1 (n : ℕ) (x : R (n+1)) : F (n+1) 1 (H n x) = K n x := by
  have hz : F (n+1) 1 (z (n+1)) = z n := z_face n 0
  rw [H_apply, map_sub, FS1, F_mul, hz, FS1, zD, sub_sub_cancel]

lemma FH2 (n : ℕ) (x : R (n+2)) :
    F (n+2) 2 (H (n+1) x) =
      K (n+1) x - H n (F (n+1) 0 x - F (n+1) 1 x) := by
  have hz : F (n+2) 2 (z (n+2)) = z (n+1) := z_face (n+1) 1
  rw [H_apply, map_sub, F_mul, hz, FS (n+1) 1 (by omega) (by omega),
    FS (n+1) 1 (by omega) (by omega), DF1, K_eq, H_apply,
    ← neg_sub (F (n+1) 0 x), map_neg (D n), map_neg, mul_neg,
    map_sub (S (n+1))]
  abel

lemma FH (n i : ℕ) (hi : 1 < i) (hi' : i ≤ n+2) (x : R (n+2)) :
    F (n+2) (i+1) (H (n+1) x) = H n (F (n+1) i x) := by
  have hz : F (n+2) (i+1) (z (n+2)) = z (n+1) := z_face (n+1) i
  rw [H_apply, map_sub, F_mul, hz, FS (n+1) i (by omega) hi',
    FS (n+1) i (by omega) hi', H_apply]
  cases i with
  | zero => omega
  | succ i => rw [DF n i (by omega) (by omega)]

lemma H_prism (n k : ℕ) (hk : k ≤ n+1) (x : R (n+2)) :
    alt (F (n+2)) (k+3) (H (n+1) x) =
      x - H n (alt (F (n+1)) (k+2) x) := by
  induction k with
  | zero =>
    rw [alt_step _ 2, alt_step _ 1, alt_one, FH0, FH1, FH2,
        alt_step _ 1, alt_one, pow_one, neg_one_zsmul, neg_one_zsmul,
        neg_one_sq, one_smul, ← sub_eq_add_neg (F (n+1) 0 x)]
    abel
  | succ k ih =>
    rw [alt_step _ (k+3), ih (by omega), FH _ _ (by omega) (by omega),
      alt_step (F (n+1)) (k+2), map_add, map_smul, sign_next (k+2), neg_smul]
    abel

/-- A positive augmentation power of a trivial group vanishes. -/
lemma trivial_power {G : Type} [Group G] [Subsingleton G] {m : ℕ} (hm : 0 < m)
    {x : ZR G} (hx : x ∈ fil G m) : x = 0 := by
  have ha := fil_anti (show 1 ≤ m by omega) hx
  rw [fil_one] at ha
  clear hx
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    rw [Subsingleton.elim g 1, diff_one]
  | zero => rfl
  | add x y _ _ h k => rw [h, k, zero_add]
  | smul a x _ h => rw [h, smul_zero]

lemma F_trivial (m i : ℕ) {x : R 1} (hx : x ∈ fil (U 1) (m+1)) :
    F 0 i x = 0 := trivial_power (Nat.succ_pos m) (fil_map (face 0 i) hx)

lemma H_one (m : ℕ) {x : R 1} (hx : x ∈ fil (U 1) (m+2)) :
    alt (F 1) 3 (H 0 x) = x := by
  have h2 : F 1 2 (H 0 x) = 0 := by
    rw [H_apply, map_sub, F_mul, FS 0 1 (by omega) (by omega),
      FS 0 1 (by omega) (by omega), F_trivial (m+1) 1 hx, F_trivial m 1 (D_mem 0 _ hx),
      map_zero, mul_zero, sub_zero]
  rw [alt_step _ 2, alt_step _ 1, alt_one, FH0, FH1, K_eq, F_trivial (m+1) 0 hx, h2,
      map_zero, smul_zero, smul_zero, add_zero, add_zero]

lemma cycle_ring (m n : ℕ) {x : ((bar ℤ).mul.powers m).X (n+1)}
    (hx : ((bar ℤ).mul.powers m).Cycle (n+1) x) :
    alt (F n) (n+2) x.val = 0 :=
  ((bar ℤ).mul.powerInc m).cycle hx

lemma fill_ring (m n : ℕ) (x : ((bar ℤ).mul.powers m).X n)
    (y : R (n+1)) (hy : y ∈ fil (U (n+1)) m) (he : alt (F n) (n+2) y = x.val) :
    ∃ z, ((bar ℤ).mul.powers m).bd n z = x := by
  let z : ((bar ℤ).mul.powers m).X (n+1) := ⟨y, hy⟩
  refine ⟨z, Subtype.ext ?_⟩
  exact (((bar ℤ).mul.powerInc m).bd n z).symm.trans he

/-- The filtered bar in rank one has the required threshold in every
degree, including degrees zero and one. -/
theorem rank_one (m : ℕ) : ((bar ℤ).mul.powers m).Vanish m := by
  intro n hn x hx
  cases n with
  | zero =>
    have h : x = 0 := Subtype.ext (trivial_power (G := U 0) hn x.property)
    exact ⟨0, by rw [map_zero, h]⟩
  | succ n =>
    cases m with
    | zero => omega
    | succ m =>
      apply fill_ring _ _ x (H n x.val) (H_mem _ _ x.property)
      cases n with
      | zero =>
        cases m with
        | zero => omega
        | succ m => exact H_one m x.property
      | succ n =>
        have hc := cycle_ring _ _ hx
        have h := H_prism n (n+1) (Nat.le_refl _) x.val
        erw [hc, map_zero, sub_zero] at h
        exact h

end
end XG.Chain.Rank
