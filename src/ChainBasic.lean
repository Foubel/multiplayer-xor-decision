import ChainFree
import Mathlib.Tactic.Abel

/-!
Ordinary unnormalised chains of simplicial abelian groups. Only the
face-face and face-degeneracy identities are needed. All groups
and all degrees are unrestricted.
-/

namespace XG.Chain
noncomputable section

/-- Alternating sum over the first `k` terms, with positive initial sign. -/
def alt {M : Type*} [AddCommGroup M] (t : ℕ → M) : ℕ → M
  | 0 => 0
  | k+1 => alt t k + (-1 : ℤ)^k • t k

@[simp] lemma alt_zero {M : Type*} [AddCommGroup M] (t : ℕ → M) : alt t 0 = 0 := rfl
lemma alt_succ {M : Type*} [AddCommGroup M] (t : ℕ → M) (k : ℕ) :
    alt t (k+1) = alt t k + (-1 : ℤ)^k • t k := rfl
@[simp] lemma alt_one {M : Type*} [AddCommGroup M] (t : ℕ → M) : alt t 1 = t 0 := by
  simp [alt]

lemma alt_congr {M : Type*} [AddCommGroup M] {t u : ℕ → M} {k : ℕ}
    (h : ∀ i, i < k → t i = u i) : alt t k = alt u k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [alt_succ, alt_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

lemma map_alt {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (t : ℕ → M) (k : ℕ) :
    f (alt t k) = alt (fun i => f (t i)) k := by
  induction k with
  | zero => exact map_zero f
  | succ k ih => rw [alt_succ, alt_succ, map_add, map_smul, ih]

lemma alt_apply {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (t : ℕ → M →ₗ[ℤ] N) (k : ℕ) (x : M) :
    alt t k x = alt (fun i => t i x) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [alt_succ, alt_succ, LinearMap.add_apply, LinearMap.smul_apply, ih]

/-- Simplicial abelian group, omitting unused degeneracy-degeneracy identities. -/
structure Sim where
  X : ℕ → Type
  [grp : ∀ n, AddCommGroup (X n)]
  d : ∀ n, ℕ → X (n+1) →ₗ[ℤ] X n
  s : ∀ n, ℕ → X n →ₗ[ℤ] X (n+1)
  dd : ∀ n i j, i ≤ j → j ≤ n+1 → ∀ u,
    d n i (d (n+1) (j+1) u) = d n j (d (n+1) i u)
  id0 : ∀ n j, j ≤ n → ∀ u, d n j (s n j u) = u
  id1 : ∀ n j, j ≤ n → ∀ u, d n (j+1) (s n j u) = u
  lt : ∀ n i j, i < j → j ≤ n+1 → ∀ u,
    d (n+1) i (s (n+1) j u) = s n (j-1) (d n i u)
  gt : ∀ n i j, j < i → i ≤ n+1 → ∀ u,
    d (n+1) (i+1) (s (n+1) j u) = s n j (d n i u)

attribute [instance] Sim.grp

namespace Sim

variable (A : Sim)

/-- Differential from degree `n+1` to degree `n`. -/
def bd (n : ℕ) := alt (A.d n) (n+2)

lemma bd_zero (x : A.X 1) : A.bd 0 x = A.d 0 0 x - A.d 0 1 x := by
  simp [bd, alt, sub_eq_add_neg]

/-- A partial alternating differential squares to zero already before
the last faces are added. -/
lemma partial_sq (n k : ℕ) (hk : k ≤ n+2) (x : A.X (n+2)) :
    alt (A.d n) k (alt (A.d (n+1)) (k+1) x) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : A.d n k (alt (A.d (n+1)) (k+1) x) =
        alt (A.d n) (k+1) (A.d (n+1) (k+1) x) := by
      rw [alt_apply, map_alt, alt_apply]
      exact alt_congr fun i hi => (A.dd n i k (by omega) (by omega) x).symm
    rw [alt_succ (A.d (n+1)), LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    conv_lhs =>
      lhs
      rw [alt_succ, LinearMap.add_apply, LinearMap.smul_apply, ih (by omega), zero_add, e]
    rw [pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

@[simp] lemma bd_bd (n : ℕ) (x : A.X (n+2)) : A.bd n (A.bd (n+1) x) = 0 :=
  A.partial_sq n _ (Nat.le_refl _) x

def Cycle : ∀ n, A.X n → Prop
  | 0, _ => True
  | n+1, x => A.bd n x = 0

@[simp] lemma cycle_zero (x : A.X 0) : A.Cycle 0 x := trivial
lemma cycle_succ (n : ℕ) (x : A.X (n+1)) : A.Cycle (n+1) x ↔ A.bd n x = 0 := Iff.rfl

lemma cycle_bd (n : ℕ) (x : A.X (n+1)) : A.Cycle n (A.bd n x) := by
  cases n with
  | zero => trivial
  | succ n => exact A.bd_bd n x

lemma cycle_sub {n : ℕ} {x y : A.X n} (hx : A.Cycle n x) (hy : A.Cycle n y) :
    A.Cycle n (x-y) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [cycle_succ] at *
    rw [map_sub, hx, hy, sub_self]

/-- Homology vanishes in degree `n`. -/
def ExactAt (n : ℕ) : Prop := ∀ x : A.X n, A.Cycle n x → ∃ y, A.bd n y = x

/-- Homology vanishes in all degrees strictly below `a`. -/
def Vanish (a : ℕ) : Prop := ∀ n, n < a → A.ExactAt n

def IsFree : Prop := ∀ n, Module.Free ℤ (A.X n)

lemma vanish_zero : A.Vanish 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

variable {A} {B C : Sim}

lemma Vanish.mono {a b : ℕ} (h : A.Vanish a) (hle : b ≤ a) : A.Vanish b :=
  fun i hi => h i (lt_of_lt_of_le hi hle)

/-- Maps commuting with faces, enough to transport chain calculations. -/
structure Hom (A B : Sim) where
  app : ∀ n, A.X n →ₗ[ℤ] B.X n
  nat : ∀ n i, i ≤ n+1 → ∀ x, B.d n i (app (n+1) x) = app n (A.d n i x)

/-- A simplicial map also commutes with degeneracies. -/
structure Map (A B : Sim) extends Hom A B where
  deg : ∀ n i, i ≤ n → ∀ x, B.s n i (app n x) = app (n+1) (A.s n i x)

namespace Hom

variable (f : Hom A B) (g : Hom B C)

def id (A : Sim) : Hom A A := ⟨fun _ => LinearMap.id, fun _ _ _ _ => rfl⟩

def comp (g : Hom B C) (f : Hom A B) : Hom A C where
  app n := (g.app n).comp (f.app n)
  nat n i hi x := by simp only [LinearMap.comp_apply, g.nat n i hi, f.nat n i hi]

lemma bd (n : ℕ) (x : A.X (n+1)) :
    B.bd n (f.app (n+1) x) = f.app n (A.bd n x) := by
  unfold Sim.bd
  rw [alt_apply, alt_apply, map_alt]
  exact alt_congr (fun i hi => f.nat _ _ (by omega) x)

lemma cycle {n : ℕ} {x : A.X n} (hx : A.Cycle n x) : B.Cycle n (f.app n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [cycle_succ] at *
    rw [f.bd, hx, map_zero]

lemma reflect {n : ℕ} (hf : ∀ i, Function.Injective (f.app i))
    {x : A.X n} (hx : B.Cycle n (f.app n x)) : A.Cycle n x := by
  cases n with
  | zero => trivial
  | succ n =>
    rw [cycle_succ] at *
    apply hf n
    rw [← f.bd, hx, map_zero]

lemma retract (r : Hom B A) (hr : ∀ n x, r.app n (f.app n x) = x)
    {n : ℕ} (h : B.ExactAt n) : A.ExactAt n := by
  intro x hx
  obtain ⟨y, hy⟩ := h _ (f.cycle hx)
  exact ⟨r.app _ y, by rw [r.bd, hy, hr]⟩

lemma of_bijective (hf : ∀ i, Function.Bijective (f.app i))
    {n : ℕ} (h : B.ExactAt n) : A.ExactAt n := by
  intro x hx
  obtain ⟨y, hy⟩ := h _ (f.cycle hx)
  obtain ⟨z, rfl⟩ := (hf _).2 y
  exact ⟨z, (hf _).1 ((f.bd n z).symm.trans hy)⟩

lemma of_bijective' (hf : ∀ i, Function.Bijective (f.app i))
    {n : ℕ} (h : A.ExactAt n) : B.ExactAt n := by
  intro x hx
  obtain ⟨x, rfl⟩ := (hf _).2 x
  obtain ⟨y, rfl⟩ := h _ (f.reflect (fun i => (hf i).1) hx)
  exact ⟨f.app _ y, f.bd _ _⟩

end Hom

end Sim
end
end XG.Chain
