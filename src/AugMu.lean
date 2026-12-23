import AugEdges

/-!
Le bord des arêtes est surjectif sur la puissance d'augmentation suivante.
Le chemin d'un élément de profondeur m+1 se relève au niveau m.
-/

namespace XG.Aug.Fox
noncomputable section
open scoped TensorProduct
open Rep

variable {F Q F' Q' : Type} [Group F] [Group Q] [Group F'] [Group Q']
  (π : F →* Q)

def mulEdge : fil F 1 ⊗[ℤ] ZR Q →ₗ[ℤ] ZR Q :=
  prodLift π (fil F 1).subtype LinearMap.id

theorem mulEdge_tmul (x : fil F 1) (z : ZR Q) :
    mulEdge π (x ⊗ₜ[ℤ] z) = z * rmap π x := rfl

theorem mulEdge_invariant (g : F) (w : fil F 1 ⊗[ℤ] ZR Q) :
    mulEdge π ((right π).shift.act g w) = mulEdge π w := by
  induction w using TensorProduct.inductionOn with
  | tmul x z =>
    rw [tensor_act, mulEdge_tmul, mulEdge_tmul, right_act, ideal_act, map_mul, rmap_atom,
      mul_assoc, ← mul_assoc (atom _), ← atom_mul, map_inv, inv_mul_cancel, atom_one, one_mul]
  | add z w hz hw => rw [map_add, map_add, map_add, hz, hw]

def mu : Full π →ₗ[ℤ] ZR Q :=
  (right π).shift.desc (mulEdge π) (mulEdge_invariant π)

@[simp] theorem mu_edge (x : F) (z : ZR Q) : mu π (edge π x z) = z * diff (π x) := by
  change z * rmap π (diff x) = _
  rw [rmap_diff]

@[simp] theorem mu_symbol (q : Q) (x : F) :
    mu π (symbol π q x) = atom (q * π x) - atom q := by
  rw [symbol, mu_edge, atom_diff]

@[simp] theorem mu_path (x : F) : mu π (path π x) = diff (π x) := by
  rw [path, symbol, mu_edge, atom_one, one_mul]

theorem mu_fil (m : ℕ) (u : Filtered π m) :
    mu π (includeF π m u) ∈ fil Q (m+1) := by
  induction u using (coeff π m).piece_induction with
  | base x z =>
    change mu π (includeF π m (filteredEdge π m x z)) ∈ _
    rw [include_edge, mu_edge]
    exact fil_mul z.property (diff_mem_fil _)
  | add s t hs ht => rw [map_add, map_add]; exact Submodule.add_mem _ hs ht

def muFiltered (m : ℕ) : Filtered π m →ₗ[ℤ] fil Q (m+1) :=
  ((mu π).comp (includeF π m)).codRestrict _ (mu_fil π m)

theorem muFiltered_val (m : ℕ) (u : Filtered π m) :
    (muFiltered π m u : ZR Q) = mu π (includeF π m u) := rfl

theorem muFiltered_edge (m : ℕ) (g : F) (z : fil Q m) :
    (muFiltered π m (filteredEdge π m g z) : ZR Q) = (z : ZR Q) * diff (π g) := by
  rw [muFiltered_val, include_edge, mu_edge]

theorem muFiltered_surj (hπ : Function.Surjective π) (m : ℕ) :
    Function.Surjective (muFiltered π m) := by
  let p := (mu π).comp (includeF π m)
  have he : fil Q (m+1) ≤ p.range := by
    intro w hw
    refine fil_succ_induction (C := fun z => z ∈ p.range) hw p.range.zero_mem
      (fun _ _ => p.range.add_mem) (fun a _ => p.range.smul_mem a) ?_
    intro z hz q
    obtain ⟨x, rfl⟩ := hπ q
    exact ⟨filteredEdge π m x ⟨z, hz⟩, muFiltered_edge π m x ⟨z, hz⟩⟩
  intro u
  obtain ⟨v, hv⟩ := he u.property
  exact ⟨v, Subtype.ext hv⟩

theorem mu_natural {π : F →* Q} {π' : F' →* Q'} {f : F →* F'} {k : Q →* Q'}
    (hs : k.comp π = π'.comp f) (w : Full π) :
    rmap k (mu π w) = mu π' (mapF hs w) := by
  induction w using (right π).piece_induction with
  | base x z =>
    change rmap k (mu π (edge π x z)) = mu π' (mapF hs (edge π x z))
    rw [mapF_edge, mu_edge, mu_edge, map_mul, rmap_diff,
      show k (π x) = π' (f x) from DFunLike.congr_fun hs _]
  | add z w hz hw => rw [map_add, map_add, map_add, map_add, hz, hw]

theorem muFiltered_natural {π : F →* Q} {π' : F' →* Q'} {f : F →* F'} {k : Q →* Q'}
    (hs : k.comp π = π'.comp f) (m : ℕ) (w : Filtered π m) :
    linFil k (m+1) (muFiltered π m w) = muFiltered π' m (mapFiltered hs m w) := by
  apply Subtype.ext
  rw [linFil_coe, muFiltered_val, muFiltered_val, mu_natural hs, include_natural hs]

theorem path_extend (z : ZR F) (g : F) :
    extend (path π) (z * diff g) = (right π).piece g (rmap π z) := by
  induction z using atom_induction with
  | zero => simp
  | add z w hz hw => rw [add_mul, map_add, hz, hw, map_add, map_add]
  | smul a z hz => rw [smul_mul_assoc, map_smul, hz, map_smul, map_smul]
  | basis x =>
    rw [atom_diff, map_sub, extend_atom, extend_atom, path_mul, add_sub_cancel_right,
      rmap_atom]
    rfl

theorem path_range {m : ℕ} {x : F} (hx : diff x ∈ fil F (m+1)) :
    ∃ z, includeF π m z = path π x := by
  let S := (includeF π m).range
  have he : ∀ w ∈ fil F (m+1), extend (path π) w ∈ S := by
    intro w hw
    refine fil_succ_induction (C := fun w => extend (path π) w ∈ S) hw ?_ ?_ ?_ ?_
    · rw [map_zero]; exact S.zero_mem
    · intro y z hy hz; rw [map_add]; exact S.add_mem hy hz
    · intro a z hz; rw [map_smul]; exact S.smul_mem _ hz
    · intro z hz g
      rw [path_extend]
      exact ⟨filteredEdge π m g ⟨rmap π z, fil_map π hz⟩, rfl⟩
  have hh := he _ hx
  rw [diff_eq, map_sub, ← atom_one, extend_atom, extend_atom, path_one, sub_zero] at hh
  exact hh

end
end XG.Aug.Fox
