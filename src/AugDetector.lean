import FiniteLift
import Clock
import Search

/-!
Contrôle indépendant des certificats finis. Une détection finie équivaut
à un noyau d'indice fini, et les témoins se relisent directement dans
un produit de groupes symétriques, sans stratégie ni mesure de probabilité.
-/
namespace XG.AugReview
variable {k m n d : ℕ} (q : Table k m n) (t : Targets m)

def QuotientDetects : Prop :=
  ∃ (N : Subgroup (FreeGroup (Fin n))), N.Normal ∧ N.FiniteIndex ∧
    ∀ w : FreeGroup (Fin m), (∀ i, FreeGroup.map (q i) w ∈ N) → score t w = 1

theorem detected_iff_quotient : Detected q t ↔ QuotientDetects q t := by
  constructor
  · rintro ⟨G, _, _, f, hf⟩
    exact ⟨f.ker, inferInstance, Subgroup.finiteIndex_ker f, hf⟩
  · rintro ⟨N, _, _, hf⟩
    refine ⟨FreeGroup (Fin n) ⧸ N, inferInstance, inferInstance, QuotientGroup.mk' N, ?_⟩
    exact fun w h => hf w (fun i => (QuotientGroup.eq_one_iff _).mp (h i))

/-- La formulation par un sous-groupe normal donne un vrai quotient fini. -/
theorem finite_quotient {j : ℕ} (hj : 0 < j) (h : Truncated q t j) :
    QuotientDetects q t :=
  (detected_iff_quotient q t).mp (FinDet.of_truncated q t j hj h)

theorem finite_witness {j : ℕ} (hj : 0 < j) (h : Truncated q t j) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : Fin k → Fin n → Fin d → Fin d,
      (∀ i a b, s i a (s i a b) = b) ∧
      ∃ c : (Fin k → Fin d) → Option (ZMod 2),
        (∃ x, c x ≠ none) ∧ ∀ e x, c (fun i => s i (q i e) (x i)) =
          (c x).map (fun b => t e + b) :=
  Clock.of_detected q t (FinDet.of_truncated q t j hj h)

variable {s : Switch k n d} (hs : Invol s)

def switches : FreeGroup (Fin n) →* (Fin k → Equiv.Perm (Fin d)) :=
  FreeGroup.lift fun a i => ⟨s i a, s i a, hs i a, hs i a⟩

def play (w : FreeGroup (Fin m)) (x : Fin k → Fin d) (i : Fin k) : Fin d :=
  switches hs (FreeGroup.map (q i) w) i (x i)

theorem play_mul (u v : FreeGroup (Fin m)) (x : Fin k → Fin d) :
    play q hs (u*v) x = play q hs u (play q hs v x) := by
  funext i
  simp only [play, map_mul, Pi.mul_apply, Equiv.Perm.mul_apply]

theorem play_of (e : Fin m) (x : Fin k → Fin d) :
    play q hs (FreeGroup.of e) x = fun i => s i (q i e) (x i) := by
  rfl

theorem play_inv (e : Fin m) (x : Fin k → Fin d) :
    play q hs (FreeGroup.of e)⁻¹ x = play q hs (FreeGroup.of e) x := by
  rfl

theorem play_mark {c : Mark k d} (hc : Marked q t s c) (w : FreeGroup (Fin m))
    (x : Fin k → Fin d) :
    c (play q hs w x) = (c x).map (fun b => (score t w).toAdd + b) := by
  induction w using FreeGroup.induction_on generalizing x with
  | one =>
    have e : play q hs 1 x = x := by funext i; simp [play]
    simp [e]
  | of e =>
    rw [play_of, hc.2]
    simp [score]
  | inv_of e ih =>
    have hn : ∀ a : ZMod 2, -a = a := by decide
    rw [play_inv, ih, map_inv, toAdd_inv, hn]
  | mul u v hu hv =>
    rw [play_mul, hu, hv, Option.map_map, map_mul, toAdd_mul]
    simp [Function.comp_def, add_assoc]

/-- Le produit des permutations locales détecte le signe d'un mot. -/
theorem witness_detects (h : Witness q t d) : Detected q t := by
  obtain ⟨_, s, hs, c, hc⟩ := h
  refine ⟨_, inferInstance, inferInstance, switches hs, ?_⟩
  intro w hw
  obtain ⟨x, hx⟩ := hc.1
  have he : play q hs w x = x := by
    funext i
    rw [play, hw i]
    rfl
  have h := play_mark q t hs hc w x
  rw [he] at h
  cases hcx : c x with
  | none => exact (hx hcx).elim
  | some b =>
    rw [hcx, Option.map_some] at h
    have hz : (score t w).toAdd = 0 := by
      exact add_right_cancel (((Option.some.inj h).symm).trans (zero_add b).symm)
    exact congrArg Multiplicative.ofAdd hz

theorem witness_valid (h : Witness q t d) : Valid q t := by
  obtain ⟨G, _, _, f, hf⟩ := witness_detects q t h
  intro w hw
  exact hf _ (fun i => by rw [hw i, map_one])

/-- Contrôle indépendant de la recherche même si le support est vide. -/
theorem run_iff_valid (h : Search.Halts q t) :
    Search.run q t h = true ↔ Valid q t := by
  obtain ⟨a,b⟩ := Search.run_spec q t h
  exact ⟨fun h => let ⟨_, hw⟩ := a h; witness_valid q t hw, b⟩

theorem detected_iff_witness : Detected q t ↔ ∃ d, Witness q t d :=
  ⟨Clock.of_detected q t, fun ⟨_, hw⟩ => witness_detects q t hw⟩

theorem exclusive (d e : ℕ) (h : Search.Refuted q t d) : ¬ Witness q t e :=
  fun hw => (Search.refuted_iff q t).mp ⟨d,h⟩ (witness_valid q t hw)

/-- Toutes les propriétés combinatoires sont équivalentes, y compris si
aucune loi de probabilité de support plein n'existe. -/
theorem criteria {N : ℕ → ℕ → ℕ} (h : Lifts N) :
    (Valid q t ↔ LatticeTest q t (N k 2)) ∧
    (LatticeTest q t (N k 2) ↔ QuotientDetects q t) ∧
    (QuotientDetects q t ↔ ∃ d, Witness q t d) := by
  have a := (valid_of_lattices q t h.lattices).trans (truncated_iff_lattice q t _)
  have b := FinDet.detected_iff q t (N k 2) (lt_of_lt_of_le (by decide : 0 < 2)
    (h.1 k 2 le_rfl)) (h.2 q 2 le_rfl)
  exact ⟨a, a.symm.trans (b.symm.trans (detected_iff_quotient q t)),
    (detected_iff_quotient q t).symm.trans (detected_iff_witness q t)⟩

end XG.AugReview
