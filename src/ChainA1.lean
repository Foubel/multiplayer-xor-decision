import ChainRankFinite
import ChainTransfer

/-!
Arbitrary-rank bar and (A1). A chain has finite support, so a coordinate
projection through a finite-rank free abelian group fixes it exactly.
A cycle is first projected and then filled. This procedure never requires
an infinite filtration or an interchange of homology with a limit.
-/

namespace XG.Chain
noncomputable section
open XG.Aug Bar

namespace Rank

variable {M : Type} [AddCommGroup M]

/-- Simultaneous finite-rank factorisation on a finite set. -/
lemma factor [Module.Free ℤ M] (s : Finset M) :
    ∃ (n : ℕ) (f : M →ₗ[ℤ] Vec n) (g : Vec n →ₗ[ℤ] M), ∀ x ∈ s, g (f x) = x := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  let u := s.biUnion (fun x => (b.repr x).support)
  let e := u.equivFin
  let f : M →ₗ[ℤ] Vec u.card := LinearMap.pi (fun i => b.coord (e.symm i).val)
  let g : Vec u.card →ₗ[ℤ] M :=
    { toFun := fun x => ∑ i : u, x (e i) • b i.val
      map_add' := by
        intro x y
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc] }
  refine ⟨u.card, f, g, ?_⟩
  intro x hx
  have hs : (b.repr x).support ⊆ u :=
    fun i hi => Finset.mem_biUnion.mpr ⟨x, hx, hi⟩
  have he (i : u) : f x (e i) = b.repr x i.val := by
    change b.repr x (e.symm (e i)).val = _
    rw [e.symm_apply_apply]
  change ∑ i : u, f x (e i) • b i.val = x
  simp only [he]
  rw [Finset.sum_coe_sort u (fun i => b.repr x i • b i)]
  exact ((b.repr x).sum_of_support_subset hs (fun i a => a • b i)
    (fun _ _ => zero_smul _ _)).symm.trans (b.linearCombination_repr x)

/-- A finite set of letters sufficient to fix an arbitrary chain. -/
lemma support (k : ℕ) (x : ZR (Multiplicative (Word M k))) :
    ∃ s : Finset M, ∀ h : M →ₗ[ℤ] M, (∀ a ∈ s, h a = a) →
      rmap (mulMap (act h k)) x = x := by
  classical
  induction x using atom_induction with
  | zero => exact ⟨∅, fun _ _ => map_zero _⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, ?_⟩
    intro h hh
    rw [map_add, hs h (fun a ha => hh a (Finset.mem_union_left _ ha)),
        ht h (fun a ha => hh a (Finset.mem_union_right _ ha))]
  | smul c x hx =>
    obtain ⟨s, hs⟩ := hx
    exact ⟨s, fun h hh => by rw [map_smul, hs h hh]⟩
  | basis v =>
    refine ⟨Finset.univ.image v.toAdd, ?_⟩
    intro h hh
    rw [rmap_atom]
    apply congrArg atom
    apply Multiplicative.toAdd.injective
    funext i
    exact hh _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

def onBar {N : Type} [AddCommGroup N] (m : ℕ) (f : M →ₗ[ℤ] N) :
    Sim.Hom ((bar M).mul.powers m) ((bar N).mul.powers m) :=
  (powerF m).onHom (Bar.map f).mul.toHom

lemma fixed (m k : ℕ) {n : ℕ} (f : M →ₗ[ℤ] Vec n) (g : Vec n →ₗ[ℤ] M)
    (x : ((bar M).mul.powers m).X k)
    (h : rmap (mulMap (act (g.comp f) k)) x.val = x.val) :
    (onBar m g).app k ((onBar m f).app k x) = x := by
  apply Subtype.ext
  exact (rmap_comp_apply (mulMap (act f k)) (mulMap (act g k)) x.val).trans h

/-- The full constant-group bar estimate, including infinite rank. -/
theorem arbitrary (M : Type) [AddCommGroup M] [Module.Free ℤ M] (m : ℕ) :
    ((bar M).mul.powers m).Vanish m := by
  intro k hk x hx
  obtain ⟨s, hs⟩ := support (M := M) k x.val
  obtain ⟨n, f, g, h⟩ := factor s
  have he := fixed m k f g x (hs _ h)
  obtain ⟨y, hy⟩ := ((GS.bound_one _).mp (finite_rank n)) m k hk _ ((onBar m f).cycle hx)
  exact ⟨(onBar m g).app _ y, ((onBar m g).bd k y).trans
    ((congrArg ((onBar m g).app k) hy).trans he)⟩

end Rank

/-- (A1) All integral augmentation powers of a connected degreewise
free simplicial abelian group have the indicated homological threshold. -/
theorem a1 (A : Sim) (hf : A.IsFree) (h0 : A.ExactAt 0) (m : ℕ) :
    (A.mul.powers m).Vanish m :=
  (powerF m).of_bar m (fun M _ _ => Rank.arbitrary M m) A hf h0

/-- Intrinsic form for the homogeneous quotient Iᵐ/Iᵐ⁺¹. -/
theorem a1_graded (A : Sim) (hf : A.IsFree) (h0 : A.ExactAt 0) (m : ℕ) :
    (A.mul.graded m).Vanish m :=
  A.mul.graded_vanish (a1 A hf h0) m

end
end XG.Chain
