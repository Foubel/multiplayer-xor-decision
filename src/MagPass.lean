import MagEliminate

/-! Ordinary augmentation and reduction to a finite alphabet. -/
namespace XG.MW
noncomputable section
open XG.Aug

variable {X : Type}

theorem weight_one_word (g : FreeGroup X) : W (fun _ => 1) 1 (diff g) := by
  induction g using FreeGroup.induction_on with
  | one => rw [diff_one]; exact W.zero _
  | of x => exact W.letter x
  | inv_of x hx =>
    have e : diff (FreeGroup.of x)⁻¹ = -(diff (FreeGroup.of x) * atom (FreeGroup.of x)⁻¹) := by
      rw [Aug.diff_eq,Aug.diff_eq,sub_mul,one_mul,← atom_mul,mul_inv_cancel,atom_one,neg_sub]
    rw [e]
    simpa using W.smul (-1) (W.mul hx (W.base (atom (FreeGroup.of x)⁻¹)))
  | mul u v hu hv =>
    rw [diff_mul]
    exact W.add (W.mul hu (W.base _)) hv

theorem weight_one {s : ℕ} {u : ZR (FreeGroup X)} (h : u ∈ fil (FreeGroup X) s) :
    W (fun _ => 1) s u := by
  induction s generalizing u with
  | zero => exact W.base _
  | succ s ih =>
    refine fil_succ_induction h (W.zero _) (fun _ _ => W.add) (fun c _ => W.smul c) ?_
    exact fun _ hx g => W.mul (ih hx) (weight_one_word g)

theorem finite_gamma (hr : Rewrite) (ht : Reflects) [Finite X] (n : ℕ) :
    delta (FreeGroup X) n ≤ gamma (FreeGroup X) n := by
  intro z hz
  exact weighted hr ht n X (fun _ => 1) (fun _ => by decide) (fun _ => le_rfl)
    (Set.toFinite _) _ (MonoidHom.id _) (by simp) z (weight_one hz)

theorem support_fix (g : FreeGroup X) :
    ∃ S : Set X, S.Finite ∧
      ∀ f : FreeGroup X →* FreeGroup X,
        (∀ x ∈ S, f (FreeGroup.of x) = FreeGroup.of x) → f g = g := by
  induction g using FreeGroup.induction_on with
  | one => exact ⟨∅,Set.finite_empty,fun f _ => map_one f⟩
  | of x => exact ⟨{x},Set.finite_singleton _,fun _ h => h x rfl⟩
  | inv_of x hx =>
    obtain ⟨S,hS,e⟩ := hx
    exact ⟨S,hS,fun f hf => by rw [map_inv,e f hf]⟩
  | mul x y hx hy =>
    obtain ⟨S,hS,e⟩ := hx
    obtain ⟨T,hT,e'⟩ := hy
    refine ⟨S ∪ T,hS.union hT,fun f hf => ?_⟩
    rw [map_mul,e f (fun a h => hf a (Or.inl h)),e' f (fun a h => hf a (Or.inr h))]

/-- Comparison for a free group on any small alphabet. -/
theorem compare (hr : Rewrite) (ht : Reflects) (X : Type) (n : ℕ) :
    delta (FreeGroup X) n = gamma (FreeGroup X) n := by
  classical
  refine le_antisymm ?_ (gamma_le_delta _ _)
  intro z hz
  obtain ⟨S, hS, h⟩ := support_fix z
  let : Finite S := hS.to_subtype
  let p : FreeGroup X →* FreeGroup S :=
    FreeGroup.lift fun x => if e : x ∈ S then FreeGroup.of ⟨x,e⟩ else 1
  let j := FreeGroup.map (Subtype.val : S → X)
  have e : j (p z) = z := h (j.comp p) (by
    intro x hx
    simp [p,j,hx])
  rw [← e]
  exact gamma_map j (finite_gamma hr ht n (delta_map p hz))

end
end XG.MW
