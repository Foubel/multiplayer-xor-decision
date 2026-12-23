import MagDef

/-!
Les sous-modules de la filtration pondérée et leurs images à l'ordre N.
Sur le quotient, un endomorphisme différant de l'identité par un opérateur
qui augmente strictement le degré est bijectif. On résout l'équation par
corrections successives, ce qui ne requiert aucune finitude du rang.
-/
namespace XG.MW.Reflection
noncomputable section
open XG.Aug

variable {X : Type} (w : X → ℕ)

def part (i : ℕ) : Submodule ℤ (ZR (FreeGroup X)) where
  carrier := {z | W w i z}
  zero_mem' := W.zero _
  add_mem' := W.add
  smul_mem' c _ := W.smul c

variable {w} {i j : ℕ} {u v : ZR (FreeGroup X)}

theorem sub (hu : W w i u) (hv : W w i v) : W w i (u-v) :=
  (part w i).sub_mem hu hv

theorem neg (hu : W w i u) : W w i (-u) :=
  (part w i).neg_mem hu

theorem left (u : ZR (FreeGroup X)) (hv : W w i v) : W w i (u*v) := by
  simpa only [Nat.zero_add] using W.mul (W.base u) hv

theorem right (hu : W w i u) (v : ZR (FreeGroup X)) : W w i (u*v) :=
  W.mul hu (W.base v)

variable (w) (N : ℕ)

abbrev Q := ZR (FreeGroup X) ⧸ part w N

def tr : ZR (FreeGroup X) →ₗ[ℤ] Q w N := (part w N).mkQ

theorem tr_surj : Function.Surjective (tr w N) := Submodule.mkQ_surjective _

theorem tr_zero {x : ZR (FreeGroup X)} : tr w N x = 0 ↔ W w N x :=
  Submodule.Quotient.mk_eq_zero (part w N)

def piece (i : ℕ) : Submodule ℤ (Q w N) := (part w i).map (tr w N)

theorem mem_piece {z : Q w N} :
    z ∈ piece w N i ↔ ∃ x, W w i x ∧ tr w N x = z := Iff.rfl

theorem piece_zero (z : Q w N) : z ∈ piece w N 0 := by
  obtain ⟨x, rfl⟩ := tr_surj w N z
  exact ⟨x, W.base x, rfl⟩

theorem piece_anti (h : i ≤ j) : piece w N j ≤ piece w N i := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, W.lower h hx, rfl⟩

theorem eq_zero {z : Q w N} (h : N ≤ i) (hz : z ∈ piece w N i) : z = 0 := by
  obtain ⟨x, hx, rfl⟩ := hz
  exact (tr_zero w N).mpr (W.lower h hx)

variable {w N}

/-- The operator minus the identity raises filtration by at least d. -/
def Raises (d : ℕ) (T : Module.End ℤ (Q w N)) : Prop :=
  ∀ i z, z ∈ piece w N i → T z - z ∈ piece w N (d+i)

namespace Raises
variable {d : ℕ} {T : Module.End ℤ (Q w N)} (h : Raises d T)
include h

theorem stable {z : Q w N} (hz : z ∈ piece w N i) : T z ∈ piece w N i := by
  have ht := piece_anti w N (Nat.le_add_left i d) (h i z hz)
  simpa only [sub_add_cancel] using (piece w N i).add_mem ht hz

theorem reflect (hd : 0 < d) {z : Q w N} (hz : T z ∈ piece w N i) :
    z ∈ piece w N i := by
  induction i with
  | zero => exact piece_zero w N z
  | succ i ih =>
    have prev := ih (piece_anti w N (Nat.le_succ i) hz)
    have ht := piece_anti w N (show i+1 ≤ d+i by omega) (h i z prev)
    simpa only [sub_sub_cancel] using (piece w N (i+1)).sub_mem hz ht

theorem injective (hd : 0 < d) : Function.Injective T := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z hz
  exact eq_zero w N le_rfl (h.reflect hd (by rw [hz]; exact Submodule.zero_mem _))

theorem solve (hd : 0 < d) (k : ℕ) (hk : N ≤ i+k)
    {z : Q w N} (hz : z ∈ piece w N i) : ∃ y, T y = z := by
  induction k generalizing i z with
  | zero =>
    exact ⟨0, by rw [map_zero, eq_zero w N hk hz]⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih (i := d+i) (by omega) (h i z hz)
    exact ⟨z-y, by rw [map_sub, hy, sub_sub_cancel]⟩

theorem bijective (hd : 0 < d) : Function.Bijective T :=
  ⟨h.injective hd, fun z => h.solve hd N (by omega) (piece_zero w N z)⟩

end Raises
end
end XG.MW.Reflection
