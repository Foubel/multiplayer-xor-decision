import MagBadCharacter

/-!
Le sous-groupe et le caractère sont fixés avant de quantifier sur la
profondeur. Les témoins dans ce sous-groupe dépendent de la profondeur.
-/

namespace XG.MW.Bad
noncomputable section

theorem chi_w_ne (m : ℕ) : chi ⟨(w m,1), w_mem m⟩ ≠ 1 := by
  rw [chi_w]
  intro e
  exact one_ne_zero (show (1 : ZMod 2) = 0 from congrArg Multiplicative.toAdd e)

theorem w_not_mem (m : ℕ) : (w m,1) ∉ (gamma H 2).map H.subtype := by
  rintro ⟨v,hv,he⟩
  have hv' : v = ⟨(w m,1), w_mem m⟩ := Subtype.ext he
  have hc : chi v = 1 := chi_kills hv
  rw [hv'] at hc
  exact chi_w_ne m hc

theorem w_deep (N : ℕ) : (w N,1) ∈ gamma Ambient N :=
  gamma_anti (show N ≤ 3*N+2 by omega) (ambient_gamma N)

theorem fails (N : ℕ) : ¬ H ⊓ gamma Ambient N ≤ (gamma H 2).map H.subtype :=
  fun h => w_not_mem N (h ⟨w_mem N, w_deep N⟩)

/-- Le caractère ne descend même pas comme fonction sur l'image de H
dans un quotient ambiant où le N-ième terme devient trivial. -/
theorem no_descent {A : Type} [Group A] (f : Ambient →* A) (N : ℕ)
    (hf : gamma Ambient N ≤ f.ker) :
    ¬ ∀ a b : H, f a.val = f b.val → chi a = chi b := by
  intro h
  have e := h ⟨_, w_mem N⟩ 1 (by
    change f (w N,1) = f 1
    rw [map_one]
    exact hf (w_deep N))
  rw [map_one] at e
  exact chi_w_ne N e

/-- Six couples de mots sur trois lettres dans chaque facteur suffisent.
Les deux projections sont surjectives, le caractère est binaire et
l'inclusion échoue à toute profondeur pour le même sous-groupe. -/
theorem counterexample :
    ∃ (g : Fin 6 → Ambient) (K : Subgroup Ambient) (c : K →* Multiplicative (ZMod 2)),
      K = Subgroup.closure (Set.range g) ∧ K.FG ∧
      (∀ v : F, (v,v) ∈ K) ∧ Function.Surjective (fun z : K => z.val.1) ∧
      Function.Surjective (fun z : K => z.val.2) ∧ gamma K 2 ≤ c.ker ∧
      (∀ N, ∃ z : K, z.val ∈ gamma Ambient N ∧ c z ≠ 1) ∧
      (∀ N, ¬ K ⊓ gamma Ambient N ≤ (gamma K 2).map K.subtype) :=
  ⟨generators, H, chi, rfl, fg, diagonal, fst_surj, snd_surj, chi_kills,
    fun N => ⟨⟨_, w_mem N⟩, w_deep N, chi_w_ne N⟩, fails⟩

end
end XG.MW.Bad

