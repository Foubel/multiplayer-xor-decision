import ChainDim
import AugFoxSim

/-! Audit du raccord à la formulation complète (C1) de la note.
L'hypothèse de cycle porte ici directement sur l'abélianisé. -/

namespace XG.AugReview
noncomputable section
open XG.Aug XG.Chain XG.Aug.Fox

def abelian : GFun where
  F G _ := Additive (Abelianization G)
  map f := (Abelianization.map f).toAdditive.toIntLinearMap
  id := by
    intro G _ x
    exact congrArg Additive.ofMul (DFunLike.congr_fun Abelianization.map_id x.toMul)
  comp := by
    intro G H K _ _ _ f g x
    exact congrArg Additive.ofMul (Abelianization.map_map_apply f (g := g) (x := x.toMul))

def ab {G : Type} [Group G] (x : G) : abelian.F G :=
  Additive.ofMul (Abelianization.of x)

theorem ab_surj (G : Type) [Group G] : Function.Surjective (@ab G _) := by
  intro x
  obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (commutator G)
    (Additive.toMul (show Additive (Abelianization G) from x))
  exact ⟨y, congrArg Additive.ofMul hy⟩

def depthGS (A : GS) (s : ℕ) : GS where
  G i := delta (A.G i) s
  d n i := coneRes s (A.d n i)
  s n i := coneRes s (A.s n i)
  dd n i j hi hj x := Subtype.ext (A.dd n i j hi hj x)
  id0 n i hi x := Subtype.ext (A.id0 n i hi x)
  id1 n i hi x := Subtype.ext (A.id1 n i hi x)
  lt n i j hi hj x := Subtype.ext (A.lt n i j hi hj x)
  gt n i j hi hj x := Subtype.ext (A.gt n i j hi hj x)

variable (A : GS)
abbrev abDepth (s : ℕ) := abelian.apply (depthGS A s)

def forget {h s : ℕ} (le : h ≤ s) : GS.Hom (depthGS A s) (depthGS A h) where
  app _ := Subgroup.inclusion (delta_anti le)
  nat _ _ _ _ := rfl

def compare {h s : ℕ} (le : h ≤ s) : Sim.Hom (abDepth A s) (abDepth A h) :=
  abelian.onHom (forget A le)

def closedPath (c n : ℕ) : delta (A.G n) (c+1) →* Multiplicative ((allEdges A c).X n) where
  toFun x := Multiplicative.ofAdd (tracePath A c n x)
  map_one' := congrArg Multiplicative.ofAdd (tracePath_one A c n)
  map_mul' x y := congrArg Multiplicative.ofAdd
    (loop_mul (dimProj (A.G n) c) ((dimProj_one _ _).mpr x.property) y)

def read (c : ℕ) : Sim.Hom (abDepth A (c+1)) (allEdges A c) where
  app n := (Abelianization.lift (closedPath A c n)).toAdditive.toIntLinearMap
  nat n i _ x := by
    obtain ⟨x, rfl⟩ := ab_surj (delta (A.G (n+1)) (c+1)) x
    exact tracePath_face A c n i x

theorem read_ab (c n : ℕ) (x : delta (A.G n) (c+1)) :
    (read A c).app n (ab x) = tracePath A c n x := rfl

theorem read_inj (c n : ℕ) : Function.Injective ((read A c).app n) := by
  intro x y he
  obtain ⟨x, rfl⟩ := ab_surj (delta (A.G n) (c+1)) x
  obtain ⟨y, rfl⟩ := ab_surj (delta (A.G n) (c+1)) y
  change tracePath A c n x = tracePath A c n y at he
  obtain ⟨t, ht⟩ := tracePath_evaluate A c n Abelianization.of
  exact (ht x).symm.trans ((congrArg t he).trans (ht y))

theorem factor (c m : ℕ) (le : c+1 ≤ m+1) (n : ℕ)
    (x : (abDepth A (m+1)).X n) :
    ∃ z, (inclusion A c m).app n z =
      (read A c).app n ((compare A le).app n x) ∧ (boundary A c m).app n z = 0 := by
  obtain ⟨x, rfl⟩ := ab_surj (delta (A.G n) (m+1)) x
  obtain ⟨z, he⟩ := tracePath_depth A c m n x x.property
  exact ⟨z, he, tracePath_boundary A c m n z ⟨x,delta_anti le x.property⟩ he⟩

theorem ab_zero (free : ∀ i, IsFreeGroup (A.G i)) (v : HDim A)
    (c m : ℕ) (le : c+1 ≤ m+1) (hc : 0 < c) (i : ℕ) (hi : c*(i+1) < m+1)
    (x : (abDepth A (m+1)).X i) (hx : (abDepth A (m+1)).Cycle i x) :
    ∃ y, (abDepth A (c+1)).bd i y = (compare A le).app i x := by
  obtain ⟨z, he, hz⟩ := factor A c m le i x
  have cz : (deepEdges A c m).Cycle i z := by
    apply (inclusion A c m).reflect (inclusion_inj A c m free)
    rw [he]
    exact (read A c).cycle ((compare A le).cycle hx)
  obtain ⟨w, hw, hwz⟩ := kernel_exact A c m free v hc i hi z hz cz
  obtain ⟨y, hy⟩ := tracePath_kernel A c m (i+1) w hw
  refine ⟨ab y, read_inj A c i ?_⟩
  refine ((read A c).bd i (ab y)).symm.trans ?_
  change (allEdges A c).bd i (tracePath A c (i+1) y) = _
  rw [hy, (inclusion A c m).bd, hwz, he]

variable {B : ℕ → Type} [∀ n, Group (B n)] (F : SimpOps B) [∀ n, IsFreeGroup (B n)]

/-- (C1) de la note. L'inclusion entre les abélianisés de sous-groupes
intrinsèques, appliquée à n'importe quel cycle, donne un bord. -/
theorem c1_complete (i h : ℕ) (hh : 2 ≤ h)
    (x : (abDepth (ofOps F) (coneA i h)).X i)
    (hx : (abDepth (ofOps F) (coneA i h)).Cycle i x) :
    ∃ y, (abDepth (ofOps F) h).bd i y =
      (compare (ofOps F) (coneA_ge i h)).app i x := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  have he : coneA i (c+1) = c*(i+1)+1 := by
    rw [coneA, Nat.succ_sub_one, Nat.mul_comm, Nat.add_comm 1]
  suffices aux : ∀ s (le : c+1 ≤ s), s = c*(i+1)+1 →
      ∀ x : (abDepth (ofOps F) s).X i, (abDepth (ofOps F) s).Cycle i x →
        ∃ y, (abDepth (ofOps F) (c+1)).bd i y = (compare (ofOps F) le).app i x by
    exact aux _ (coneA_ge i (c+1)) he x hx
  intro s le hs
  subst s
  exact ab_zero (ofOps F) (fun n => inferInstanceAs (IsFreeGroup (B n))) (Chain.hdim F)
    c (c*(i+1)) le (by omega) i (Nat.lt_succ_self _)

end
end XG.AugReview
