import Words
import AugFil

/-! From a lift to exponent lattices. No comparison theorem for the dimension
subgroups of a free group is used. -/
namespace XG
open Aug RightDiff
noncomputable section
variable {G R : Type} [Group G] [Ring R]

theorem delta2_zero (f : G →* Multiplicative R) {g : G} (hg : g ∈ delta G 2) :
    f g = 1 := by
  let u := fun x => (f x).toAdd
  have v : Van 2 u := by
    rw [Van]
    intro x
    rw [Van]
    intro y
    funext a
    simp [D, u]
  have h := (van_iff 2 u).mp v _ (mem_delta.mp hg)
  rw [Aug.diff_eq, map_sub, extend_atom, ← atom_one, extend_atom] at h
  have : (f g).toAdd = 0 := by simpa [u] using h
  exact congrArg Multiplicative.ofAdd this

variable {k m n : ℕ} (q : Table k m n) (t : Targets m)

theorem exact_deep (s : ℕ) {w : FreeGroup (Fin m)} (h : exactWord q w) :
    deepWord q s w := by
  intro i
  rw [h i, deep, diff_one]
  exact Submodule.zero_mem _

def LiftAt (q : Table k m n) (s d : ℕ) : Prop :=
  ∀ w, deepWord q s w → ∃ v, deep d v ∧ ∀ i, FreeGroup.map (q i) v = FreeGroup.map (q i) w

theorem LiftAt.preserve {s : ℕ} (h : LiftAt q s 2)
    {A : Type} [Ring A] (f : FreeGroup (Fin m) →* Multiplicative A)
    {w} (hw : deepWord q s w) :
    ∃ z, exactWord q z ∧ f z = f w := by
  obtain ⟨v,hv,he⟩ := h w hw
  refine ⟨w*v⁻¹, fun i => ?_, ?_⟩
  · rw [map_mul, map_inv, he, mul_inv_cancel]
  · rw [map_mul, map_inv, delta2_zero f ((delta_deep (by decide : 0 < 2)).mpr hv),
      inv_one, mul_one]

theorem LiftAt.lattices {s : ℕ} (h : LiftAt q s 2) :
    lattice (exactWord q) = lattice (deepWord q s) := by
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, exact_deep q s hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z,hz,he⟩ := h.preserve q (exponents _) hw
    exact ⟨z,hz,congrArg Multiplicative.toAdd he⟩

theorem Lifts.lattices {N : ℕ → ℕ → ℕ} (h : Lifts N) : LatticeEquality N :=
  fun q => LiftAt.lattices q (h.2 q 2 le_rfl)

theorem LiftAt.valid {s : ℕ} (h : LiftAt q s 2) :
    Valid q t ↔ Truncated q t s := by
  constructor
  · intro h' w hw
    obtain ⟨z,hz,he⟩ := h.preserve q (score t) hw
    exact he.symm.trans (h' z hz)
  · exact fun h' w hw => h' w (exact_deep q s hw)

theorem score_counts (w : FreeGroup (Fin m)) :
    (score t w).toAdd = ∑ i, (exponents _ w).toAdd i • t i := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of e =>
    simp [score, exponents, ite_smul]
  | inv_of e ih => simp only [map_inv, toAdd_inv, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, ih]
  | mul x y hx hy =>
    simp only [map_mul, toAdd_mul, Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy]

def LatticeTest (q : Table k m n) (t : Targets m) (s : ℕ) : Prop :=
  ∀ z ∈ lattice (deepWord q s), ∑ e, z e • t e = 0

theorem truncated_iff_lattice (s : ℕ) : Truncated q t s ↔ LatticeTest q t s := by
  constructor
  · rintro h z ⟨w, hw, rfl⟩
    rw [← score_counts, h w hw]
    rfl
  · intro h w hw
    have e := h _ ⟨w, hw, rfl⟩
    rw [← score_counts] at e
    exact congrArg Multiplicative.ofAdd e

theorem valid_of_lattices {N : ℕ → ℕ → ℕ} (h : LatticeEquality N) :
    Valid q t ↔ Truncated q t (N k 2) := by
  rw [truncated_iff_lattice, LatticeTest, ← h q]
  constructor
  · rintro a z ⟨w, hw, rfl⟩
    rw [← score_counts, a w hw]
    rfl
  · intro a w hw
    have e := a _ ⟨w, hw, rfl⟩
    rw [← score_counts] at e
    exact congrArg Multiplicative.ofAdd e
end
end XG
