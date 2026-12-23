import AugEvaluate

/-!
Les objets de la suite de Fox pour un groupe simplicial. Les changements
de générateurs peuvent être des mots quelconques. Les morphismes
simpliciaux ne font intervenir ni choix de bases ni représentants.
-/

namespace XG.Aug.Fox
noncomputable section
open XG.Chain

variable (A : GS) (c m : ℕ)

theorem proj_square {G H : Type} [Group G] [Group H] (f : G →* H) :
    (dimMap f c).comp (dimProj G c) = (dimProj H c).comp f := rfl

def baseActs : Acts A (dimGS A c).algebra where
  r n := right (dimProj (A.G n) c)
  face n i := right_respects (proj_square c (A.d n i))
  degen n i := right_respects (proj_square c (A.s n i))

def filActs : Acts A ((dimGS A c).powers m) where
  r n := coeff (dimProj (A.G n) c) m
  face n i := coeff_respects (proj_square c (A.d n i)) m
  degen n i := coeff_respects (proj_square c (A.s n i)) m

abbrev allEdges : Sim := (baseActs A c).shift.coin
abbrev deepEdges : Sim := (filActs A c m).shift.coin

def inclusion : Sim.Hom (deepEdges A c m) (allEdges A c) where
  app n := includeF (dimProj (A.G n) c) m
  nat n i _ := include_natural (proj_square c (A.d n i)) m

theorem inclusion_inj (free : ∀ n, IsFreeGroup (A.G n)) (n : ℕ) :
    Function.Injective ((inclusion A c m).app n) := by
  have := free n
  have := freeTr_dim (A.G n) c m
  exact includeF_inj (dimProj (A.G n) c) m

def boundary : Sim.Hom (deepEdges A c m) ((dimGS A c).powers (m+1)) where
  app n := muFiltered (dimProj (A.G n) c) m
  nat n i _ := muFiltered_natural (proj_square c (A.d n i)) m

theorem boundary_surj (n : ℕ) : Function.Surjective ((boundary A c m).app n) :=
  muFiltered_surj _ (dimProj_surj (A.G n) c) m

def tracePath (n : ℕ) (x : A.G n) : (allEdges A c).X n :=
  path (dimProj (A.G n) c) x

@[simp] theorem tracePath_one (n : ℕ) : tracePath A c n 1 = 0 := path_one _

theorem tracePath_face (n i : ℕ) (x : A.G (n+1)) :
    (allEdges A c).d n i (tracePath A c (n+1) x) = tracePath A c n (A.d n i x) :=
  mapF_path (proj_square c (A.d n i)) x

theorem tracePath_depth (n : ℕ) (x : A.G n) (hx : x ∈ delta (A.G n) (m+1)) :
    ∃ z, (inclusion A c m).app n z = tracePath A c n x :=
  path_range _ (mem_delta.mp hx)

theorem tracePath_kernel (n : ℕ) (z : (deepEdges A c m).X n)
    (hz : (boundary A c m).app n z = 0) :
    ∃ x : delta (A.G n) (c+1), tracePath A c n x = (inclusion A c m).app n z := by
  obtain ⟨x, hx, he⟩ := kernel_path (dimProj (A.G n) c) (dimProj_surj _ _)
    (w := (inclusion A c m).app n z) (congrArg Subtype.val hz)
  exact ⟨⟨x, (dimProj_one _ _).mp hx⟩, he⟩

theorem tracePath_boundary (n : ℕ) (z : (deepEdges A c m).X n)
    (x : delta (A.G n) (c+1)) (he : (inclusion A c m).app n z = tracePath A c n x) :
    (boundary A c m).app n z = 0 := by
  apply Subtype.ext
  change mu (dimProj (A.G n) c) ((inclusion A c m).app n z) = 0
  rw [he, tracePath, mu_path, (dimProj_one _ _).mpr x.property, diff_one]

theorem tracePath_evaluate (n : ℕ) {P : Type} [CommGroup P]
    (f : delta (A.G n) (c+1) →* P) :
    ∃ t : (allEdges A c).X n →ₗ[ℤ] Additive P,
      ∀ x : delta (A.G n) (c+1), t (tracePath A c n x) = Additive.ofMul (f x) :=
  evaluate_exists (π := dimProj (A.G n) c) (fun x => dimProj_one c x)
    (dimProj_surj _ _) f

theorem deepEdges_vanish (free : ∀ n, IsFreeGroup (A.G n)) {a : ℕ}
    (h : ((dimGS A c).powers m).Vanish a) : (deepEdges A c m).Vanish a :=
  (filActs A c m).shift.coin_vanish free ((filActs A c m).shiftSplitting free)
    (Acts.tensor_free (A.powers_free 1) ((dimGS A c).powers_free m))
    (Sim.tensor_right (A.powers 1) ((dimGS A c).powers_free m) h)

theorem kernel_exact (free : ∀ n, IsFreeGroup (A.G n)) (v : HDim A)
    (hc : 0 < c) (i : ℕ) (hi : c*(i+1) < m+1) :
    (deepEdges A c m).ExactIn (fun n => LinearMap.ker ((boundary A c m).app n)) i := by
  refine (boundary A c m).ker_exact (boundary_surj A c m) ?_ (v c (m+1) (i+1) hi)
  apply deepEdges_vanish A c m free (a := i+1) _ i (Nat.lt_succ_self _)
  intro j hj
  apply v
  have he := Nat.mul_le_mul_left c (Nat.le_of_lt_succ hj)
  rw [Nat.mul_succ] at hi
  omega

end
end XG.Aug.Fox
