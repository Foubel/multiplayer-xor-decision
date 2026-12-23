import Mathlib.Algebra.Group.Hom.Basic

/- A small fragment of the cone argument, Cone.md §2–3.
   In applications h : B (n+1) →* P is quotient by the last-face boundaries.
   No commutativity of P is required. Only the displayed identities are used. -/
namespace ConeStep
variable {B : ℕ → Type*} [∀ n, Group (B n)]

structure Ops (B : ℕ → Type*) [∀ n, Group (B n)] where
  d : ∀ n, ℕ → B (n+1) →* B n
  s : ∀ n, ℕ → B n →* B (n+1)
  id0 : ∀ n j, j ≤ n → ∀ u, d n j (s n j u) = u
  id1 : ∀ n j, j ≤ n → ∀ u, d n (j+1) (s n j u) = u
  lt : ∀ n i j, i < j → j ≤ n+1 → ∀ u,
      d (n+1) i (s (n+1) j u) = s n (j-1) (d n i u)
  gt : ∀ n i j, j < i → i ≤ n+1 → ∀ u,
      d (n+1) (i+1) (s (n+1) j u) = s n j (d n i u)
  conn : ∀ v, ∃ e, d 0 0 e = 1 ∧ d 0 1 e = v

variable (F : Ops B)

/-- Induction on products of elements each killed by one face. -/
theorem generate (n : ℕ) (P : B (n+1) → Prop)
    (mul : ∀ x y, P x → P y → P (x*y))
    (ker : ∀ i, i ≤ n+1 → ∀ x, F.d n i x = 1 → P x)
    (x : B (n+1)) : P x := by
  induction n with
  | zero =>
    obtain ⟨e, he, hx⟩ := F.conn (F.d 0 1 x)
    have h := mul (x*e⁻¹) e (ker 1 (by decide) _ (by
      rw [map_mul, map_inv, hx, mul_inv_cancel])) (ker 0 (by decide) _ he)
    simpa using h
  | succ n ih =>
    let g := F.s (n+1) 0
    have hg : ∀ y, P (g y) := by
      apply ih (fun y => P (g y))
      · intro a b ha hb
        rw [map_mul]
        exact mul _ _ ha hb
      · intro i hi y hy
        cases i with
        | zero =>
          let b := F.s (n+1) 1 y
          have hb : P b := ker 0 (by omega) _ (by
            unfold b
            rw [F.lt _ 0 1 (by decide) (by omega), hy, map_one])
          have ha : P (g y * b⁻¹) := ker 1 (by omega) _ (by
            unfold g b
            rw [map_mul, map_inv, F.id1 _ 0 (by omega), F.id0 _ 1 (by omega),
                mul_inv_cancel])
          simpa using mul _ _ ha hb
        | succ i =>
          apply ker (i+1+1) (by omega)
          unfold g
          rw [F.gt _ _ 0 (by omega) hi, hy, map_one]
    let t := g (F.d (n+1) 0 x)
    have hx : P (x*t⁻¹) := ker 0 (by omega) _ (by
      unfold t g
      rw [map_mul, map_inv, F.id0 _ _ (by omega), mul_inv_cancel])
    simpa using mul _ t hx (hg _)

variable {n : ℕ} {P : Type*} [Group P]
def Cycle (F : Ops B) (n : ℕ) (z : B (n+1)) : Prop :=
  ∀ i, i ≤ n+1 → F.d n i z = 1

def Last (F : Ops B) (n : ℕ) (h : B (n+1) →* P) : Prop :=
  ∀ u, (∀ i, i ≤ n+1 → F.d (n+1) i u = 1) → h (F.d (n+1) (n+2) u) = 1

lemma away (j : ℕ) (hj : j ≤ n+1) (z : B (n+1)) (hz : Cycle F n z)
    (i : ℕ) (hi : i ≤ n+2) (a : i ≠ j) (b : i ≠ j+1) :
    F.d (n+1) i (F.s (n+1) j z) = 1 := by
  by_cases e : i < j
  · rw [F.lt _ _ _ e hj, hz _ (by omega), map_one]
  · have eq : i = i-1+1 := by omega
    rw [eq, F.gt _ (i-1) j (by omega) (by omega), hz _ (by omega), map_one]

/-- Moving a single nontrivial face to the last position. -/
theorem isolated (h : B (n+1) →* P) (hh : Last F n h)
    (j : ℕ) (hj : j ≤ n+2) (u : B (n+2)) (z : B (n+1)) (hz : Cycle F n z)
    (one : ∀ i, i ≤ n+2 → i ≠ j → F.d (n+1) i u = 1)
    (val : F.d (n+1) j u = z) : h z = 1 := by
  by_cases e : j = n+2
  · subst j
    rw [← val]
    exact hh u (fun i hi => one i (by omega) (by omega))
  · have jj : j ≤ n+1 := by omega
    apply isolated h hh (j+1) (by omega) (u⁻¹ * F.s (n+1) j z) z hz
    · intro i hi hin
      rw [map_mul, map_inv]
      by_cases a : i = j
      · subst i
        rw [val, F.id0 _ _ jj, inv_mul_cancel]
      · rw [one i hi a, away F j jj z hz i hi a hin, inv_one, mul_one]
    · rw [map_mul, map_inv, one _ (by omega) (by omega), F.id1 _ _ jj,
          inv_one, one_mul]
termination_by n+2-j

def br {G : Type*} [Group G] (g z : G) := g*z*(z*g)⁻¹

/-- A commutator with a cycle is a cycle. -/
lemma brCycle (x z : B (n+1)) (hz : Cycle F n z) : Cycle F n (br x z) := by
  intro i hi
  simp [br, hz i hi]

lemma localCommute (h : B (n+1) →* P) (hh : Last F n h)
    (z : B (n+1)) (hz : Cycle F n z)
    (k : ℕ) (hk : k ≤ n+1) (x : B (n+1)) (hx : F.d n k x = 1) :
    h x * h z = h z * h x := by
  suffices hhx : h (br x z) = 1 by
    simpa only [br, map_mul, map_inv, mul_inv_eq_one] using hhx
  by_cases hlt : k < n+1
  · apply isolated F h hh (k+1) (by omega)
      (br (F.s (n+1) (k+1) x) (F.s (n+1) k z)) _ (brCycle F x z hz)
    · intro i hi hin
      by_cases eq : i = k
      · subst i
        simp [br, F.lt n k (k+1) (by omega) (by omega) x, hx]
      · simp [br, away F k hk z hz i hi eq hin]
    · simp [br, F.id0 (n+1) (k+1) (by omega), F.id1 (n+1) k hk]
  · have eq : k = n+1 := by omega
    subst k
    apply isolated F h hh (n+1) (by omega)
      (br (F.s (n+1) n x) (F.s (n+1) (n+1) z)) _ (brCycle F x z hz)
    · intro i hi hin
      by_cases e : i = n+2
      · subst i
        simp [br, F.gt n (n+1) n (by omega) (by omega) x, hx]
      · simp [br, away F (n+1) hk z hz i hi hin e]
    · simp [br, F.id1 (n+1) n (by omega), F.id0 (n+1) (n+1) hk]

theorem central (h : B (n+1) →* P) (hh : Last F n h)
    (z : B (n+1)) (hz : Cycle F n z) (x : B (n+1)) : h x * h z = h z * h x := by
  apply generate F n (fun u => h u * h z = h z * h u) _ (localCommute F h hh z hz)
  intro a b ha hb
  rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- The noncommutative defect descends to an additive obstruction.
    The codomain operation is written multiplicatively. -/
def defect {A : Type*} [Group A] (h : B (n+1) →* P) (hh : Last F n h)
    (f p : A →* B (n+1))
    (hf : ∀ a i, i ≤ n+1 → F.d n i (f a) = F.d n i (p a)) : A →* P where
  toFun x := h (f x * (p x)⁻¹)
  map_one' := by simp
  map_mul' x y := by
    have hz : Cycle F n (f y * (p y)⁻¹) := by
      intro i hi
      rw [map_mul, map_inv, hf _ i hi, mul_inv_cancel]
    have hc := central F h hh _ hz ((p x)⁻¹)
    rw [map_mul f, map_mul p, mul_inv_rev, mul_assoc (f x), ← mul_assoc (f y),
        ← mul_assoc (f x), map_mul h, map_mul h (f x), map_mul h (f x)]
    rw [mul_assoc, ← hc, ← mul_assoc]

/-- A multiplicative version of the alternating sum in increasing dimension.
    Evaluation on a list of central elements gives ∏ᵢ fᵢ^((-1)^(m-i)). -/
def alt (t : ℕ → P) : ℕ → P
  | 0 => t 0
  | k+1 => t (k+1) * (alt t k)⁻¹

/-- If all faces are cycles, the alternating product is trivial. -/
theorem altFaces (h : B (n+1) →* P) (hh : Last F n h) (w : B (n+2))
    (cyc : ∀ i, i ≤ n+2 → Cycle F n (F.d (n+1) i w)) :
    alt (fun i => h (F.d (n+1) i w)) (n+2) = 1 := by
  let d := F.d (n+1)
  have cut : ∀ k, k ≤ n+2 → ∃ u,
      (∀ i, i < k → d i u = 1) ∧ (∀ i, k < i → i ≤ n+2 → d i u = d i w) ∧
      Cycle F n (d k u) ∧ h (d k u) = alt (fun i => h (d i w)) k := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨w, fun i hi => False.elim (Nat.not_lt_zero _ hi),
        fun _ _ _ => rfl, cyc 0 hk, rfl⟩
    | succ k ih =>
      obtain ⟨u, h0, hA, hu, he⟩ := ih (by omega)
      have kj : k ≤ n+1 := by omega
      let v := u * (F.s (n+1) k (d k u))⁻¹
      have l : ∀ i, i ≤ n+2 → i ≠ k → i ≠ k+1 → d i v = d i u := by
        intro i hi a b
        unfold v
        rw [map_mul, map_inv, show d i (F.s (n+1) k (d k u)) = 1 from
          away F k kj _ hu i hi a b, inv_one, mul_one]
      have r : d (k+1) v = d (k+1) w * (d k u)⁻¹ := by
        unfold v
        rw [map_mul, map_inv, hA _ (by omega) hk, F.id1 _ _ kj]
      refine ⟨v, ?_, ?_, ?_, ?_⟩
      · intro i hi
        by_cases ie : i = k
        · subst i
          unfold v
          rw [map_mul, map_inv, F.id0 _ _ kj, mul_inv_cancel]
        · rw [l i (by omega) ie (by omega), h0 _ (by omega)]
      · intro i hi hi'
        rw [l i hi' (by omega) (by omega), hA _ (by omega) hi']
      · intro i hi
        rw [r, map_mul, map_inv, hu _ hi, cyc _ hk _ hi, inv_one, mul_one]
      · rw [r, map_mul, map_inv, he, alt]
  obtain ⟨u, h0, _, _, he⟩ := cut (n+2) (Nat.le_refl _)
  exact he.symm.trans (hh u (fun i hi => h0 i (by omega)))

variable {A C : Type*} [Group A] [Group C]

theorem defect_alt (h : B (n+1) →* P) (hh : Last F n h)
    (f p : A →* B (n+1))
    (hf : ∀ a i, i ≤ n+1 → F.d n i (f a) = F.d n i (p a))
    (e : ℕ → C →* A) (f' p' : C →* B (n+2))
    (nf : ∀ i, i ≤ n+2 → ∀ u, F.d (n+1) i (f' u) = f (e i u))
    (np : ∀ i, i ≤ n+2 → ∀ u, F.d (n+1) i (p' u) = p (e i u))
    (w : C) :
    alt (fun i => (defect F h hh f p hf) (e i w)) (n+2) = 1 := by
  let v := f' w * (p' w)⁻¹
  have eq : ∀ i, i ≤ n+2 → F.d (n+1) i v = f (e i w) * (p (e i w))⁻¹ := by
    intro i hi
    unfold v
    rw [map_mul, map_inv, nf _ hi, np _ hi]
  have hc : ∀ i, i ≤ n+2 → Cycle F n (F.d (n+1) i v) := by
    intro i hi j hj
    rw [eq i hi, map_mul, map_inv, hf _ j hj, mul_inv_cancel]
  have E : ∀ k, k ≤ n+2 → alt (fun i => (defect F h hh f p hf) (e i w)) k =
      alt (fun i => h (F.d (n+1) i v)) k := by
    intro k hk
    induction k with
    | zero =>
      rw [alt, alt, eq _ hk]
      rfl
    | succ k ih =>
      rw [alt, alt, eq _ hk, ih (by omega)]
      rfl
  exact (E _ (Nat.le_refl _)).trans (altFaces F h hh _ hc)

theorem defect_on_cycle (h : B (n+1) →* P) (hh : Last F n h)
    (f p : A →* B (n+1))
    (hf : ∀ a i, i ≤ n+1 → F.d n i (f a) = F.d n i (p a))
    (x : A) (T : B (n+2)) (face : ∀ i, i ≤ n+1 → F.d (n+1) i T = 1)
    (last : F.d (n+1) (n+2) T = p x) :
    defect F h hh f p hf x = h (f x) := by
  change h (f x * (p x)⁻¹) = _
  rw [map_mul, map_inv, ← last, hh T face, inv_one, mul_one]

#print axioms ConeStep.generate
#print axioms ConeStep.isolated
#print axioms ConeStep.central
#print axioms ConeStep.altFaces
#print axioms ConeStep.defect_alt
#print axioms ConeStep.defect_on_cycle

end ConeStep

