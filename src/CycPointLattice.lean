import CycPointSum

/-! Exact and truncated lattices in actual basepoint coordinates. -/
namespace XG.Cyclic.Origin
noncomputable section

open Pointed (Away readAt)

variable {m n k : ℕ} (q : Table k m n) (o : Fin m)

def exactAt : Set (Away o → ℤ) :=
  Pointed.lattice (fun w => ∀ i, readAt o q i w = 1)

/-- Here h is the vanishing depth. The last retained degree is h-1. -/
def deepAt (h : ℕ) : Set (Away o → ℤ) :=
  Pointed.lattice (fun w => ∀ i, deep h (readAt o q i w))

theorem image_of_words {F : FreeGroup (Fin m) → Prop} {P : FreeGroup (Away o) → Prop}
    (hi : ∀ w, P w → F (insert o w)) (hr : ∀ w, F w → P (remove o w))
    (hz : ∀ w, F w → weight m w = 1) :
    lattice F = extend o '' Pointed.lattice P := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨_,⟨remove o w,hr w hw,rfl⟩,remove_exponents o (hz w hw)⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨insert o w,hi w hw,insert_exponents o w⟩

theorem exact_image (hk : 0 < k) : lattice (exactWord q) = extend o '' exactAt q o := by
  apply image_of_words
  · intro w hw i
    rw [read_insert,hw i,map_one]
  · intro w hw i
    rw [read_remove,hw i,map_one]
  · exact fun _ => weight_exact q hk

theorem deep_image (hk : 0 < k) {h : ℕ} (hh : 2 ≤ h) :
    lattice (deepWord q h) = extend o '' deepAt q o h := by
  apply image_of_words
  · intro w hw i
    rw [read_insert]
    exact Pointed.deep_map _ (hw i)
  · intro w hw i
    rw [read_remove]
    exact Pointed.deep_map _ (hw i)
  · exact fun _ => weight_deep q hk hh

theorem exact_bijOn (hk : 0 < k) :
    Set.BijOn (extend o) (exactAt q o) (lattice (exactWord q)) := by
  rw [exact_image q o hk]
  exact (extend_injective o).injOn.bijOn_image

theorem deep_bijOn (hk : 0 < k) {h : ℕ} (hh : 2 ≤ h) :
    Set.BijOn (extend o) (deepAt q o h) (lattice (deepWord q h)) := by
  rw [deep_image q o hk hh]
  exact (extend_injective o).injOn.bijOn_image

variable (p : Fin m)

/-- Change of actual base clause by restoring one coordinate and omitting another. -/
def rebase : (Away o → ℤ) ≃+ (Away p → ℤ) :=
  (extendEquiv o).trans (extendEquiv p).symm

@[simp] theorem rebase_apply (z : Away o → ℤ) (e : Away p) :
    rebase o p z e = extend o z e.val := rfl

@[simp] theorem extend_rebase (z : Away o → ℤ) :
    extend p (rebase o p z) = extend o z :=
  extend_restrict p (extend_zero o z)

theorem rebase_exact (hk : 0 < k) :
    rebase o p '' exactAt q o = exactAt q p := by
  apply Set.image_injective.mpr (extend_injective p)
  rw [Set.image_image]
  simp only [extend_rebase,← exact_image q p hk,← exact_image q o hk]

theorem rebase_deep (hk : 0 < k) {h : ℕ} (hh : 2 ≤ h) :
    rebase o p '' deepAt q o h = deepAt q p h := by
  apply Set.image_injective.mpr (extend_injective p)
  rw [Set.image_image]
  simp only [extend_rebase,← deep_image q p hk hh,← deep_image q o hk hh]

theorem rebase_pairing {A : Type*} [AddCommGroup A] (t : Fin m → A) (z : Away o → ℤ) :
    ∑ e : Away p, (rebase o p z e) • (t e.val - t p) =
      ∑ e : Away o, z e • (t e.val - t o) := by
  rw [← pairing,← pairing,extend_rebase]

end
end XG.Cyclic.Origin
