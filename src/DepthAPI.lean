import DepthDef
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Integral augmentation powers, including the convention I⁰ = ℤ[G].
The zeroth power in the submodule semiring would instead be the scalars. -/
namespace XG
noncomputable section
open scoped Pointwise
open MonoidAlgebra
variable {G H : Type} [Group G] [Group H]

def fil (G : Type) [Group G] : ℕ → Submodule ℤ (MonoidAlgebra ℤ G)
  | 0 => ⊤
  | n+1 => (aug G)^(n+1)

def rmap (f : G →* H) : MonoidAlgebra ℤ G →ₐ[ℤ] MonoidAlgebra ℤ H :=
  (mapDomainRingHom ℤ f).toIntAlgHom

@[simp] theorem rmap_single (f : G →* H) (g : G) (z : ℤ) :
    rmap f (single g z) = single (f g) z := mapDomain_single

@[simp] theorem rmap_diff (f : G →* H) (g : G) :
    rmap f (diff g) = diff (f g) := by simp [diff]

@[simp] theorem fil_zero : fil G 0 = ⊤ := rfl
@[simp] theorem fil_one : fil G 1 = aug G := by rw [fil, pow_one]
theorem fil_pos {n : ℕ} (h : 0 < n) : fil G n = (aug G)^n := by
  cases n with
  | zero => contradiction
  | succ => rfl

theorem diff_mem (g : G) : diff g ∈ aug G := Submodule.subset_span ⟨g, rfl⟩

theorem diff_eq (g : G) : diff g = of ℤ G g - 1 := rfl
@[simp] theorem diff_one : diff (1 : G) = 0 := by rw [diff_eq, map_one, sub_self]

theorem diff_mul (g h : G) : diff (g*h) = diff g * of ℤ G h + diff h := by
  simp only [diff_eq, map_mul, sub_mul, one_mul, sub_add_sub_cancel]

theorem mul_diff (g h : G) : diff (g*h) = of ℤ G g * diff h + diff g := by
  simp only [diff_eq, map_mul, mul_sub, mul_one, sub_add_sub_cancel]

theorem aug_right {x : MonoidAlgebra ℤ G} (hx : x ∈ aug G) (y : MonoidAlgebra ℤ G) :
    x * y ∈ aug G := by
  induction y using MonoidAlgebra.induction_on with
  | add y z a b => rw [mul_add]; exact (aug G).add_mem a b
  | smul a y h => rw [mul_smul_comm]; exact (aug G).smul_mem _ h
  | of g =>
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h,rfl⟩ := hx
      rw [eq_sub_of_add_eq (diff_mul h g).symm]
      exact (aug G).sub_mem (diff_mem _) (diff_mem _)
    | zero => simp
    | add x y _ _ a b => rw [add_mul]; exact (aug G).add_mem a b
    | smul a x _ h => rw [smul_mul_assoc]; exact (aug G).smul_mem _ h

theorem aug_left (x : MonoidAlgebra ℤ G) {y : MonoidAlgebra ℤ G} (hy : y ∈ aug G) :
    x * y ∈ aug G := by
  induction x using MonoidAlgebra.induction_on with
  | add y z a b => rw [add_mul]; exact (aug G).add_mem a b
  | smul a y h => rw [smul_mul_assoc]; exact (aug G).smul_mem _ h
  | of g =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨h,rfl⟩ := hy
      rw [eq_sub_of_add_eq (mul_diff g h).symm]
      exact (aug G).sub_mem (diff_mem _) (diff_mem _)
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact (aug G).add_mem a b
    | smul a x _ h => rw [mul_smul_comm]; exact (aug G).smul_mem _ h

theorem fil_succ (n : ℕ) : fil G (n+1) = fil G n * aug G := by
  cases n with
  | zero =>
    rw [fil_one, fil_zero]
    apply le_antisymm
    · intro x hx
      simpa using Submodule.mul_mem_mul (show (1 : MonoidAlgebra ℤ G) ∈ (⊤ : Submodule ℤ _) from Submodule.mem_top) hx
    · exact Submodule.mul_le.mpr (fun x _ y hy => aug_left x hy)
  | succ n => rw [fil, pow_succ, fil]

theorem fil_right {n : ℕ} {x : MonoidAlgebra ℤ G} (hx : x ∈ fil G n)
    (y : MonoidAlgebra ℤ G) : x * y ∈ fil G n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [fil_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [mul_assoc]
      exact Submodule.mul_mem_mul ha (aug_right hb _)
    · intro a b p q; rw [add_mul]; exact Submodule.add_mem _ p q

theorem fil_left (x : MonoidAlgebra ℤ G) {n : ℕ} {y : MonoidAlgebra ℤ G}
    (hy : y ∈ fil G n) : x * y ∈ fil G n := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [fil_succ] at hy ⊢
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      rw [← mul_assoc]
      exact Submodule.mul_mem_mul (ih ha) hb
    · intro a b p q; rw [mul_add]; exact Submodule.add_mem _ p q

theorem fil_add (m n : ℕ) : fil G (m+n) = fil G m * fil G n := by
  induction n with
  | zero =>
    rw [Nat.add_zero,fil_zero]
    apply le_antisymm
    · intro x hx
      simpa using Submodule.mul_mem_mul hx (show (1 : MonoidAlgebra ℤ G) ∈ (⊤ : Submodule ℤ _) from Submodule.mem_top)
    · exact Submodule.mul_le.mpr (fun x hx y _ => fil_right hx y)
  | succ n ih => rw [← Nat.add_assoc,fil_succ,ih,fil_succ,mul_assoc]

theorem fil_mul {m n : ℕ} {x y : MonoidAlgebra ℤ G}
    (hx : x ∈ fil G m) (hy : y ∈ fil G n) : x*y ∈ fil G (m+n) := by
  rw [fil_add]
  exact Submodule.mul_mem_mul hx hy

theorem fil_anti {m n : ℕ} (h : m ≤ n) : fil G n ≤ fil G m := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [fil_add]
  exact Submodule.mul_le.mpr (fun x hx y _ => fil_right hx y)

theorem aug_map (f : G →* H) {x : MonoidAlgebra ℤ G} (hx : x ∈ aug G) :
    rmap f x ∈ aug H := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨g,rfl⟩ := hx; rw [rmap_diff]; exact diff_mem _
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem fil_map (f : G →* H) {n : ℕ} {x : MonoidAlgebra ℤ G} (hx : x ∈ fil G n) :
    rmap f x ∈ fil H n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [fil_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [map_mul]
      exact Submodule.mul_mem_mul (ih ha) (aug_map f hb)
    · intro a b p q; rw [map_add]; exact Submodule.add_mem _ p q

def delta (G : Type) [Group G] (n : ℕ) : Subgroup G where
  carrier := {g | diff g ∈ fil G n}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change diff _ ∈ fil G n
    rw [diff_mul]
    exact (fil G n).add_mem (fil_right hx _) hy
  inv_mem' {x} hx := by
    change diff _ ∈ fil G n
    have e := (mul_diff x⁻¹ x).symm
    rw [inv_mul_cancel,diff_one] at e
    rw [eq_neg_of_add_eq_zero_right e]
    exact (fil G n).neg_mem (fil_left _ hx)

theorem mem_delta {s : ℕ} {g : G} : g ∈ delta G s ↔ diff g ∈ fil G s := Iff.rfl
theorem delta_deep {s : ℕ} (hs : 0 < s) {g : G} : g ∈ delta G s ↔ deep s g := by
  rw [mem_delta, fil_pos hs, deep]

theorem delta_anti {m n : ℕ} (h : m ≤ n) : delta G n ≤ delta G m :=
  fun _ hx => fil_anti h hx

theorem delta_map (f : G →* H) {n : ℕ} {x : G} (hx : x ∈ delta G n) :
    f x ∈ delta H n := by
  rw [mem_delta, ← rmap_diff]
  exact fil_map f hx

instance delta_normal (s : ℕ) : (delta G s).Normal where
  conj_mem _ h a := delta_map (MulAut.conj a).toMonoidHom h

end
end XG
