import AugFun
import DepthAPI
import Differences
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
Le critère par différences finies vaut aussi à l'ordre zéro.
La filtration de départ utilise bien I⁰ = ℤ[G].
-/

namespace XG.Aug
noncomputable section
open scoped Pointwise

variable {G H L R : Type} [Group G] [Group H] [Group L] [Ring R]

@[simp] theorem rmap_atom (f : G →* H) (g : G) : rmap f (atom g) = atom (f g) :=
  rmap_single f g 1

@[simp] theorem rmap_id_apply (z : ZR G) : rmap (MonoidHom.id G) z = z := by
  induction z using atom_induction with
  | zero => rw [map_zero]
  | add s t hs ht => rw [map_add, hs, ht]
  | smul n s hs => rw [map_smul, hs]
  | basis g => rw [rmap_atom, MonoidHom.id_apply]

theorem rmap_comp_apply (f : G →* H) (g : H →* L) (z : ZR G) :
    rmap g (rmap f z) = rmap (g.comp f) z := by
  induction z using atom_induction with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  | smul n s hs => rw [map_smul, map_smul, map_smul, hs]
  | basis x => simp

theorem diff_mem_fil (g : G) : diff g ∈ fil G 1 := by rw [fil_one]; exact diff_mem _

theorem fil_succ_induction {C : ZR G → Prop} {n : ℕ} {z : ZR G}
    (hz : z ∈ fil G (n+1)) (zero : C 0)
    (add : ∀ x y, C x → C y → C (x + y))
    (smul : ∀ (c : ℤ) x, C x → C (c • x))
    (step : ∀ x ∈ fil G n, ∀ g, C (x * diff g)) : C z := by
  rw [fil_succ] at hz
  refine Submodule.mul_induction_on hz ?_ add
  intro x hx y hy
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨g, rfl⟩ := hy; exact step _ hx g
  | zero => rwa [mul_zero]
  | add y z _ _ a b => rw [mul_add]; exact add _ _ a b
  | smul c y _ h => rw [mul_smul_comm]; exact smul _ _ h

theorem fil_map_surjective (f : G →* H) (hf : Function.Surjective f)
    {n : ℕ} {z : ZR H} (hz : z ∈ fil H n) : ∃ w ∈ fil G n, rmap f w = z := by
  have c0 (n : ℕ) : ∃ w ∈ fil G n, rmap f w = 0 := ⟨0, Submodule.zero_mem _, map_zero _⟩
  have ca (n : ℕ) (x y : ZR H) (hx : ∃ w ∈ fil G n, rmap f w = x)
      (hy : ∃ w ∈ fil G n, rmap f w = y) : ∃ w ∈ fil G n, rmap f w = x+y := by
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a+b, Submodule.add_mem _ ha hb, map_add _ _ _⟩
  have cs (n : ℕ) (c : ℤ) (x : ZR H) (hx : ∃ w ∈ fil G n, rmap f w = x) :
      ∃ w ∈ fil G n, rmap f w = c • x := by
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨c • a, Submodule.smul_mem _ _ ha, map_smul _ _ _⟩
  induction n generalizing z with
  | zero =>
    refine atom_induction z (c0 _) (ca _) (cs _) ?_
    intro h
    obtain ⟨g, rfl⟩ := hf h
    exact ⟨atom g, Submodule.mem_top, rmap_atom f g⟩
  | succ n ih =>
    refine fil_succ_induction hz (c0 _) (ca _) (cs _) ?_
    intro x hx h
    obtain ⟨g, rfl⟩ := hf h
    obtain ⟨w, hw, rfl⟩ := ih hx
    exact ⟨w * diff g, fil_mul hw (diff_mem_fil _), by rw [map_mul, rmap_diff]⟩

theorem rmap_surjective (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (rmap f) := by
  intro z
  obtain ⟨w, _, hw⟩ := fil_map_surjective f hf (show z ∈ fil H 0 from Submodule.mem_top)
  exact ⟨w, hw⟩

theorem fil_map_weight (f : G →* H) {c : ℕ} (h : ∀ g, diff (f g) ∈ fil H c)
    {n : ℕ} {z : ZR G} (hz : z ∈ fil G n) : rmap f z ∈ fil H (c*n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ]
    refine fil_succ_induction (C := fun z => rmap f z ∈ fil H (c*n+c)) hz ?_ ?_ ?_ ?_
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro a x hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
    · intro x hx g; rw [map_mul, rmap_diff]; exact fil_mul (ih hx) (h g)

open RightDiff

theorem van_iff (n : ℕ) (f : G → R) :
    Van n f ↔ ∀ z ∈ fil G n, extend f z = 0 := by
  induction n generalizing f with
  | zero =>
    rw [Van]
    constructor
    · intro h z _
      have e : extend f = 0 := by
        apply atom_ext
        intro g
        rw [extend_atom, h]
        rfl
      rw [e, LinearMap.zero_apply]
    · intro h
      funext g
      exact (extend_atom f g).symm.trans (h _ Submodule.mem_top)
  | succ n ih =>
    rw [Van]
    constructor
    · intro h z hz
      refine fil_succ_induction (C := fun z => extend f z = 0) hz (map_zero _) ?_ ?_ ?_
      · intro x y hx hy; rw [map_add, hx, hy, zero_add]
      · intro a x hx; rw [map_smul, hx, smul_zero]
      · intro x hx g
        rw [extend_mul_diff]
        exact (ih _).mp (h g) x hx
    · intro h g
      apply (ih _).mpr
      intro x hx
      exact (extend_mul_diff f x g).symm.trans (h _ (fil_mul hx (diff_mem_fil _)))

theorem van_pow {c : ℕ} {f : G → R} (hf : Van (c+1) f) (a : ℕ) :
    Van (c*a+1) (fun g => f g ^ a) := by
  induction a with
  | zero =>
    rw [Nat.mul_zero, Van]
    intro x
    rw [Van]
    ext g
    simp [D]
  | succ a ih =>
    rw [Nat.mul_succ]
    simpa only [Pi.mul_def, pow_succ] using product (c*a) c ih hf

theorem van_from_linear {n : ℕ} (f : ZR G →ₗ[ℤ] R)
    (hf : ∀ z ∈ fil G n, f z = 0) : Van n (fun g => f (atom g)) := by
  rw [van_iff, extend_linear]
  exact hf

end
end XG.Aug
