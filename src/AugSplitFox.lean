import AugSplit

/-!
Les coordonnées de Fox fournissent une section équivariante.
Chaque arête g(x−1) reçoit l'étiquette g dans le premier facteur.
-/

namespace XG.Aug.Rep
noncomputable section
open scoped TensorProduct

variable {ι F : Type} [Group F] (b : FreeGroupBasis ι F)

def edge (i : ι) (g : F) : fil F 1 := (ideal F).act g (step (b i))

theorem edge_val (i : ι) (g : F) : (edge b i g : ZR F) = atom g * diff (b i) := rfl

theorem edge_act (h : F) (i : ι) (g : F) :
    (ideal F).act h (edge b i g) = edge b i (h*g) :=
  ((ideal F).mul h g (step (b i))).symm

def edges : (ι →₀ ZR F) →ₗ[ℤ] fil F 1 :=
  (endpoint b).codRestrict _ (endpoint_aug b)

@[simp] theorem edges_single (i : ι) (g : F) :
    edges b (Finsupp.single i (atom g)) = edge b i g :=
  Subtype.ext (endpoint_single b i (atom g))

theorem edges_surj : Function.Surjective (edges b) := by
  intro x
  exact ⟨fox b x, Subtype.ext (endpoint_fox_aug b x.property)⟩

theorem edge_induction {C : fil F 1 → Prop} (x : fil F 1)
    (zero : C 0) (base : ∀ i g, C (edge b i g)) (add : ∀ x y, C x → C y → C (x + y))
    (smul : ∀ (c : ℤ) x, C x → C (c • x)) : C x := by
  obtain ⟨v, rfl⟩ := edges_surj b x
  induction v using Finsupp.induction_linear with
  | zero => rwa [map_zero]
  | add v w hv hw => rw [map_add]; exact add _ _ hv hw
  | single i z =>
    induction z using atom_induction with
    | zero => rw [Finsupp.single_zero, map_zero]; exact zero
    | basis g => rw [edges_single]; exact base _ _
    | add z w hz hw => rw [Finsupp.single_add, map_add]; exact add _ _ hz hw
    | smul a z hz => rw [← Finsupp.smul_single, map_smul]; exact smul _ _ hz

def markEdge (i : ι) : ZR F →ₗ[ℤ] ZR F ⊗[ℤ] fil F 1 :=
  extend (fun g => atom g ⊗ₜ[ℤ] edge b i g)

def mark : fil F 1 →ₗ[ℤ] ZR F ⊗[ℤ] fil F 1 :=
  (Finsupp.lsum ℤ (markEdge b)).comp ((fox b).comp (fil F 1).subtype)

@[simp] theorem mark_apply (i : ι) (g : F) :
    mark b (edge b i g) = atom g ⊗ₜ[ℤ] edge b i g := by
  change Finsupp.lsum ℤ (markEdge b) (fox b (atom g * diff (b i))) = _
  rw [fox_mul_gen, Finsupp.lsum_single, markEdge, extend_atom]

def foxSplitting (b : FreeGroupBasis ι F) : Splitting (ideal F) where
  pack := mark b
  sum x := by
    induction x using edge_induction b with
    | zero => rw [map_zero, map_zero]
    | base i g => rw [mark_apply, sumAtoms_tmul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul a x hx => rw [map_smul, map_smul, hx]
  equiv g x := by
    induction x using edge_induction b with
    | zero => simp
    | base i h => rw [edge_act, mark_apply, mark_apply, tensor_act, regular_act, atom_mul, edge_act]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | smul a x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

def freeSplitting (F : Type) [Group F] [IsFreeGroup F] : Splitting (ideal F) :=
  foxSplitting (IsFreeGroup.basis F)

end
end XG.Aug.Rep
