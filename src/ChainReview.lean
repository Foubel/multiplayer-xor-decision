import GridCorrection
import ConeCube

/-!
Contrôles des §§3–5 dans le vocabulaire des axes. On redonne les deux
cas de (7') séparément pour distinguer l'usage des profondeurs ambiantes
et celui des profondeurs dans les noyaux. Les lemmes valent pour les
opérations construites dans GridCorrection.
-/

namespace XG.Grid
namespace Review

variable {k m n : ℕ} (q : Table k m n) {T M : Finset (Fin k)} {X : Type}

/-- Le sous-groupe par axes est un rétracte. La double condition de
`level` équivaut exactement à la profondeur dans le libre de ces axes. -/
theorem level_letters (T : Finset (Fin k)) (X : Type) (s : ℕ) :
    level q T X s = (delta (FreeGroup (Letters q T X)) s).map (emb q T X) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨x, rfl⟩ := hz.1
    have d := delta_map (cutLetters q T X) hz.2
    rw [cut_emb] at d
    exact ⟨x, d, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, delta_map (emb q T X) hx⟩

/-- La couleur auxiliaire ne varie dans aucune cellule prescrite. -/
theorem time_full {r : ℕ} {p : Cube.Pair k} (h : Cube.Good Finset.univ r p) :
    Cube.time p = start := by
  funext i x
  have hn : i ∉ p.2 := fun hi => h.off i hi (Finset.mem_univ _)
  simp [Cube.time, start, hn]

variable [Nonempty X] {b ℓ : ℕ} {z : G q X}

/-- Estimation dans le libre des axes même si les paramètres se déplacent. -/
theorem moving_weight (hM : 3 ≤ M.card) (h : T ⊆ M) (V : Finset (Fin k))
    (t : Fin k → X → Bool) (ht : ∀ i, i ∉ V → ∀ x, t i x = false)
    (hz : z ∈ A q T M X) (b : ℕ) :
    Multi.operate q hM b t z ∈
      (delta (FreeGroup (Letters q (T ∪ V) X)) (b+1)).map (emb q (T ∪ V) X) := by
  rw [← level_letters]
  exact ⟨Multi.operate_axes q hM b h t hz V ht,
    Multi.operate_weight q hM b t (A_mono h (Finset.Subset.refl _) hz)⟩

/-- Bloc propre. Le contrôle dans les seuls noyaux voisins suffit. -/
theorem proper_gain (hM : 3 ≤ M.card) (hp : M ≠ Finset.univ)
    (hb : 2 ≤ b) (h : T ⊆ M) (hz : z ∈ rel q T M X ℓ)
    (hN : ∀ i, i ∉ M → z ∈ rel q T (insert i M) X (1 + ℓ * (b * Mᶜ.card))) :
    Multi.operate q hM b start z⁻¹ * z ∈ rel q T M X (ℓ+1) := by
  have ne : ¬ (Finset.univ : Finset (Fin k)) ⊆ M :=
    fun hu => hp (Finset.Subset.antisymm (Finset.subset_univ _) hu)
  obtain ⟨i, _, hi⟩ := Finset.not_subset.mp ne
  have e : colors M = Mᶜ.card := by
    rw [← Multi.card_J hM, Multi.J, ite_eq_right hp]
  refine Multi.operate_raise q hM b hb h hz ?_ ?_
  · rw [price, e]
    exact rel_delta (hN i hi)
  · rw [price, e]
    exact hN

/-- Bloc entier. La profondeur supplémentaire est celle du libre des axes.
Aucune profondeur dans un noyau fictif n'est requise. -/
theorem full_gain (hM : 3 ≤ (Finset.univ : Finset (Fin k)).card) (hb : 2 ≤ b)
    (hz : z ∈ rel q T Finset.univ X ℓ)
    (hG : z ∈ (delta (FreeGroup (Letters q T X)) (1 + ℓ * b)).map (emb q T X)) :
    Multi.operate q hM b start z⁻¹ * z ∈ rel q T Finset.univ X (ℓ+1) := by
  rw [← level_letters] at hG
  refine Multi.operate_raise q hM b hb (Finset.subset_univ _) hz ?_ ?_
  · simpa [price, colors] using hG.2
  · exact fun i hi => (hi (Finset.mem_univ _)).elim


section Kernel
open Aug
open scoped Pointwise

variable {W : Type} [Group W] (N : Subgroup W) [N.Normal]

/-- Le terme à droite est bien le produit de deux idéaux bilatères.
Le degré zéro de la filtration vaut toute l'algèbre. -/
theorem kpow_step (p : ℕ) :
    Kpow N.subtype (p+1) = Kpow N.subtype p * Kpow N.subtype 1 := by
  apply le_antisymm
  · intro z hz
    refine Col.kstep hz (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
      (fun a _ => Submodule.smul_mem _ a) ?_
    intro x hx u
    apply Submodule.mul_mem_mul hx
    simpa only [one_mul, rmap_diff, Subgroup.coe_subtype] using kprod N.subtype 1 (diff_mem_fil u)
  · refine Submodule.mul_le.mpr ?_
    intro x hx y hy
    refine k_induction (C := fun z => x*z ∈ Kpow N.subtype (p+1)) hy ?_ ?_
    · intro w z hz
      rw [← mul_assoc]
      exact kprod_right (Col.kright hx w) hz
    · intro y z h₁ h₂
      rw [mul_add]
      exact Submodule.add_mem _ h₁ h₂

/-- Identification aux puissances positives du noyau de l'application
d'algèbres du §4. -/
theorem kpow_eq {d : ℕ} (hd : 0 < d) :
    Kpow N.subtype d = (LinearMap.ker (rmap (QuotientGroup.mk' N)).toLinearMap)^d := by
  have e : Aug.Exact N.subtype (QuotientGroup.mk' N) := by
    refine ⟨QuotientGroup.mk'_surjective N, fun x => ?_⟩
    constructor
    · intro hx
      exact ⟨⟨x, (QuotientGroup.eq_one_iff x).mp hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact (QuotientGroup.eq_one_iff _).mpr y.property
  rw [e.ker_eq]
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => rw [pow_one]
    | succ d => rw [kpow_step, pow_succ, ih (by omega)]


/-- Énoncé (4) avec les noyaux effectifs des applications de groupes.
Une expression formelle témoigne des occurrences marquées. -/
theorem colored {I : Type} [DecidableEq I] [IsFreeGroup W]
    (F : I → Subgroup W) [∀ i, (F i).Normal] (J : Finset I) (b : ℕ) (hb : 1 ≤ b) :
    ∃ θ : Finset I → ZR W →ₗ[ℤ] ZR W,
      (∀ z, ∑ B ∈ J.powerset, θ B z = z) ∧
      (∀ B z, ∃ E : Col.Form F, E.lin = θ B z ∧ ∀ i ∈ B, E.grade i b) ∧
      (∀ i ∈ J, ∀ B, i ∉ B → ∀ z ∈
        (LinearMap.ker (rmap (QuotientGroup.mk' (F i))).toLinearMap)^(b*J.card),
        θ B z = 0) := by
  let R := Col.uniform F J (fun i _ => inferInstance) b
  refine ⟨R.θ, R.total, fun B z => Col.Form.realize (R.graded B z), ?_⟩
  intro i hi B hB z hz
  refine R.kill i hi B hB z (Or.inr ?_)
  rw [kpow_eq (F i) (Nat.mul_pos hb (Finset.card_pos.mpr ⟨i, hi⟩))]
  exact hz

end Kernel
end Review
end XG.Grid

