import ChainExact

/-!
The prism calculation and the homotopy associated to an extra last
degeneracy. Neither a normalisation theorem nor degeneracy-degeneracy
identities are used here.
-/

namespace XG.Chain
noncomputable section

lemma alt_step {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (t : ℕ → M →ₗ[ℤ] N) (k : ℕ) (x : M) :
    alt t (k+1) x = alt t k x + (-1 : ℤ)^k • t k x := by
  rw [alt_succ, LinearMap.add_apply, LinearMap.smul_apply]

lemma sign_next (k : ℕ) : (-1 : ℤ)^(k+1) = -((-1 : ℤ)^k) := by
  rw [pow_succ, mul_neg_one]

lemma sign_twice {M : Type*} [AddCommGroup M] (k : ℕ) (x : M) :
    (-1 : ℤ)^k • ((-1 : ℤ)^k • x) = x := by
  rw [← mul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

namespace Sim

variable {A B : Sim}

/-- Face identities for the maps forming a simplicial homotopy.
The two endpoint maps are defined by the extreme faces. -/
structure Hty (A B : Sim) where
  h : ∀ n, ℕ → A.X n →ₗ[ℤ] B.X (n+1)
  mid : ∀ n i, i < n → ∀ u,
    B.d n (i+1) (h n i u) = B.d n (i+1) (h n (i+1) u)
  lt : ∀ n i j, i < j → j ≤ n+1 → ∀ u,
    B.d (n+1) i (h (n+1) j u) = h n (j-1) (A.d n i u)
  gt : ∀ n i j, j < i → i ≤ n+1 → ∀ u,
    B.d (n+1) (i+1) (h (n+1) j u) = h n j (A.d n i u)

namespace Hty

variable (H : Hty A B)

def prism (n : ℕ) := alt (H.h n) (n+1)
def lo (n : ℕ) := (B.d n 0).comp (H.h n 0)
def hi (n : ℕ) := (B.d n (n+1)).comp (H.h n n)

lemma first (n k : ℕ) (hk : k+1 ≤ n+1) (x : A.X (n+1)) :
    alt (B.d (n+1)) (k+1) (H.h (n+1) (k+1) x) =
      H.h n k (alt (A.d n) (k+1) x) := by
  rw [alt_apply, alt_apply, map_alt]
  exact alt_congr (fun i hi => H.lt n i (k+1) hi hk x)

lemma last (n k : ℕ) (hk : k+1 ≤ n+1) (x : A.X (n+1)) :
    B.d (n+1) (k+2) (alt (H.h (n+1)) (k+1) x) =
      alt (H.h n) (k+1) (A.d n (k+1) x) := by
  rw [alt_apply, map_alt, alt_apply]
  exact alt_congr (fun i hi => H.gt n (k+1) i hi hk x)

/-- A cut prism has two end faces. All other terms cancel in pairs. -/
lemma partial_prism (n k : ℕ) (hk : k ≤ n+1) (x : A.X (n+1)) :
    alt (B.d (n+1)) (k+2) (alt (H.h (n+1)) (k+1) x) +
      alt (H.h n) k (alt (A.d n) (k+1) x) =
    B.d (n+1) 0 (H.h (n+1) 0 x) - B.d (n+1) (k+1) (H.h (n+1) k x) := by
  induction k with
  | zero => simp [alt, sub_eq_add_neg]
  | succ k ih =>
    have e := ih (by omega)
    rw [alt_step (H.h (n+1)) (k+1), map_add, map_smul]
    rw [alt_step (B.d (n+1)) (k+2), H.last n k hk]
    rw [alt_step (B.d (n+1)) (k+2), alt_step (B.d (n+1)) (k+1)
        (H.h (n+1) (k+1) x), H.first n k hk]
    rw [alt_step (A.d n) (k+1), map_add, map_smul,
        alt_step (H.h n) k (alt (A.d n) (k+1) x)]
    rw [sign_next (k+1), neg_smul, neg_smul, smul_add, smul_add,
        sign_twice, smul_neg, sign_twice, ← H.mid (n+1) k hk]
    rw [sign_next k, neg_smul, neg_smul]
    rw [eq_sub_iff_add_eq.mpr e]
    abel

lemma prism_cycle {n : ℕ} {x : A.X n} (hx : A.Cycle n x) :
    B.bd n (H.prism n x) = H.lo n x - H.hi n x := by
  cases n with
  | zero => simp [bd_zero, prism, lo, hi]
  | succ n =>
    have e := H.partial_prism n (n+1) (Nat.le_refl _) x
    change A.bd n x = 0 at hx
    unfold bd at hx
    rw [hx, map_zero, add_zero] at e
    exact e

/-- A homotopy from the zero map to the identity contracts cycles. -/
lemma contract (T : Hty A A) (hl : ∀ n x, T.lo n x = 0)
    (hh : ∀ n x, T.hi n x = x) (n : ℕ) : A.ExactAt n := by
  intro x hx
  exact ⟨-T.prism _ x, by rw [map_neg, T.prism_cycle hx, hl, hh, zero_sub, neg_neg]⟩

/-- Relative version on a kernel, where each homotopy operator preserves
the kernel. -/
lemma kernel (T : Hty A A) (p : Hom A B)
    (hl : ∀ n x, p.app n x = 0 → T.lo n x = 0)
    (hh : ∀ n x, T.hi n x = x)
    (pres : ∀ n i, i ≤ n → ∀ x, p.app n x = 0 → p.app (n+1) (T.h n i x) = 0)
    (n : ℕ) : A.ExactIn (fun j => LinearMap.ker (p.app j)) n := by
  intro x hx h
  refine ⟨-T.prism _ x, ?_, ?_⟩
  · rw [LinearMap.mem_ker, map_neg, prism, alt_apply, map_alt]
    have e (k : ℕ) (hk : k ≤ n+1) : alt (fun i => p.app (n+1) (T.h n i x)) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [alt_succ, ih (by omega), pres n k (by omega) x hx, smul_zero, zero_add]
    rw [e _ (by omega), neg_zero]
  · rw [map_neg, T.prism_cycle h, hl n x hx, hh, zero_sub, neg_neg]

end Hty

/-- Extra last degeneracy with trivial augmentation. -/
structure Extra (A : Sim) where
  t : ∀ n, A.X n →ₗ[ℤ] A.X (n+1)
  last : ∀ n x, A.d n (n+1) (t n x) = x
  face : ∀ n i, i ≤ n+1 → ∀ x, A.d (n+1) i (t (n+1) x) = t n (A.d n i x)
  zero : ∀ x, A.d 0 0 (t 0 x) = 0

namespace Extra
variable (E : Extra A)

/-- Collapse to the added last vertex, starting just after `i`. -/
def cut : ∀ n, ℕ → A.X n →ₗ[ℤ] A.X (n+1)
  | 0, _ => E.t 0
  | n+1, i => if i ≤ n then
        (E.t (n+1)).comp ((cut n i).comp (A.d n (n+1)))
      else E.t (n+1)

lemma cut_lt (n i : ℕ) (hi : i ≤ n) (x : A.X (n+1)) :
    E.cut (n+1) i x = E.t (n+1) (E.cut n i (A.d n (n+1) x)) := by
  rw [cut, ite_eq_left hi]
  rfl

lemma cut_last (n : ℕ) : E.cut n n = E.t n := by
  cases n with
  | zero => rfl
  | succ n => rw [cut, ite_eq_right (by omega)]

lemma cut_zero (n : ℕ) (x : A.X n) : A.d n 0 (E.cut n 0 x) = 0 := by
  induction n with
  | zero => exact E.zero x
  | succ n ih => rw [E.cut_lt n 0 (by omega), E.face _ _ (by omega), ih, map_zero]

lemma cut_mid (n i : ℕ) (hi : i < n) (x : A.X n) :
    A.d n (i+1) (E.cut n i x) = A.d n (i+1) (E.cut n (i+1) x) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [E.cut_lt n i (by omega), E.face _ _ (by omega)]
    by_cases h : i = n
    · subst i
      rw [E.cut_last, E.last, E.cut_last, E.face _ _ (by omega)]
    · rw [E.cut_lt n (i+1) (by omega), E.face _ _ (by omega), ih (by omega)]

lemma cut_before (n i j : ℕ) (hij : i < j) (hj : j ≤ n+1) (x : A.X (n+1)) :
    A.d (n+1) i (E.cut (n+1) j x) = E.cut n (j-1) (A.d n i x) := by
  induction n with
  | zero =>
    have : j = 1 := by omega
    subst j
    rw [E.cut_last, E.face _ _ (by omega)]
    rfl
  | succ n ih =>
    by_cases h : j = n+2
    · subst j
      rw [E.cut_last, E.face _ _ (by omega), show n+2-1 = n+1 from rfl, E.cut_last]
    · rw [E.cut_lt (n+1) j (by omega), E.face _ _ (by omega), ih (by omega),
          E.cut_lt n (j-1) (by omega), A.dd n i (n+1) (by omega) (by omega)]

lemma cut_after (n i j : ℕ) (hji : j < i) (hi : i ≤ n+1) (x : A.X (n+1)) :
    A.d (n+1) (i+1) (E.cut (n+1) j x) = E.cut n j (A.d n i x) := by
  induction n with
  | zero =>
    have : i = 1 := by omega
    subst i
    rw [E.cut_lt 0 j (by omega), E.last]
  | succ n ih =>
    rw [E.cut_lt (n+1) j (by omega)]
    by_cases h : i = n+2
    · subst i
      rw [E.last]
    · rw [E.face _ _ (by omega), ih (by omega), E.cut_lt n j (by omega),
          A.dd n i (n+1) (by omega) (by omega)]

def homotopy : Hty A A where
  h := E.cut
  mid := E.cut_mid
  lt := E.cut_before
  gt := E.cut_after

lemma lo (n : ℕ) (x : A.X n) : E.homotopy.lo n x = 0 := E.cut_zero n x

lemma hi (n : ℕ) (x : A.X n) : E.homotopy.hi n x = x := by
  change A.d n (n+1) (E.cut n n x) = x
  rw [E.cut_last, E.last]

include E in
lemma exactAt (n : ℕ) : A.ExactAt n := E.homotopy.contract E.lo E.hi n

end Extra
end Sim
end
end XG.Chain
