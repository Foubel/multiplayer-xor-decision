import ConeBoxes
import ConeFin
import ConeDef

/-! Du remplissage des faces numérotées à celui de toutes les parties propres
non vides, en gardant exactement les restrictions prescrites. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} (q : Table k m n)

/-- Entrée numérique du cône en dimension d+1, sous forme ambiante. -/
def Numbered : Prop :=
  ∀ (S : Finset (Fin k)) (d h : ℕ), 2 ≤ h →
    ∀ a : ℕ → G q (Fin (d+2)),
      (∀ i, i ≤ d+2 → a i ∈ rel q S S (Fin (d+2)) (coneQ (d+1) h)) →
      (∀ i j, i ≤ j → j ≤ d+1 →
        pull q (skip d i) (a (j+1)) = pull q (skip d j) (a i)) →
      ∃ z ∈ rel q S S (Fin (d+3)) h,
        ∀ i, i ≤ d+2 → pull q (skip (d+1) i) z = a i

/-- Conclusion intrinsèque sur la famille de faces arbitraires. -/
def FillK : Prop :=
  ∀ (S : Finset (Fin k)), 3 ≤ S.card → ∀ h : ℕ, 2 ≤ h →
    ∀ a : Board q, Coherent id (Face S) a →
      (∀ U, Face S U → a U ∈ rel q S S (Fin k) (coneQ (S.card-2) h)) →
      ∃ z ∈ rel q S S (Fin k) h, ∀ U, Face S U → Agree (Over U) z (a U)

variable {q}

theorem face_erase {S : Finset (Fin k)} (size : 3 ≤ S.card) {i : Fin k} (hi : i ∈ S) :
    Face S (S.erase i) := by
  have hc := Finset.card_erase_of_mem hi
  exact ⟨Finset.card_pos.mp (by omega), Finset.erase_subset _ _, by omega⟩

private theorem factor_skip {X : Type} {d : ℕ} (f : X → Fin (d+2))
    (i : Fin (d+2)) (hi : ∀ x, f x ≠ i) : ∃ g, skip d i.val ∘ g = f := by
  have he (x : X) := skip_exists d i.val (by omega) (f x)
    (fun h => hi x (Fin.ext h))
  exact ⟨fun x => (he x).choose, funext fun x => (he x).choose_spec⟩

theorem Numbered.fillK (fill : Numbered q) : FillK q := by
  intro S hs h hh a coh deep
  let d := S.card - 3
  have hd : S.card = d + 3 := by unfold d; omega
  let e : Fin (d+3) → Fin k := fun i => ((Finset.equivFinOfCardEq hd).symm i).1
  have he (i) : e i ∈ S := ((Finset.equivFinOfCardEq hd).symm i).2
  have inj : Function.Injective e :=
    fun _ _ heq => (Finset.equivFinOfCardEq hd).symm.injective (Subtype.ext heq)
  let r := Function.invFun e
  have er (i) (hi : i ∈ S) : e (r i) = i := by
    refine Function.invFun_eq ⟨Finset.equivFinOfCardEq hd ⟨i,hi⟩, ?_⟩
    simp [e]
  let p (i : ℕ) : Fin (d+3) := ⟨min i (d+2), by omega⟩
  let F (i : ℕ) := S.erase (e (p i))
  have hF (i : ℕ) := face_erase hs (he (p i))
  let v (i : ℕ) := e ∘ skip (d+1) i
  have hv (i) (hi : i ≤ d+2) (x) : v i x ∈ F i := by
    refine Finset.mem_erase.mpr ⟨?_,he _⟩
    intro eq
    have H := congrArg Fin.val (inj eq)
    rw [show (p i).val = i from Nat.min_eq_left hi] at H
    exact skip_omit _ _ _ H
  let b (i : ℕ) := pull q (v i) (a (F i))
  have db (i) (_hi : i ≤ d+2) :
      b i ∈ rel q S S (Fin (d+2)) (coneQ (d+1) h) := by
    have dd := deep (F i) (hF i)
    rw [show S.card-2 = d+1 by omega] at dd
    exact pull_rel _ dd
  have cb (i j) (hij : i ≤ j) (hj : j ≤ d+1) :
      pull q (skip d i) (b (j+1)) = pull q (skip d j) (b i) := by
    have eq : v (j+1) ∘ skip d i = v i ∘ skip d j := by
      unfold v
      rw [Function.comp_assoc, Function.comp_assoc, skip_skip _ _ _ hij]
    unfold b
    rw [pull_comp, pull_comp, eq]
    apply coh.pair (fun _ _ h n s => h.down n s) (hF (j+1)) (hF i)
    intro x
    refine ⟨?_, hv i (by omega) _⟩
    change (v i ∘ skip d j) x ∈ F (j+1)
    rw [← eq]
    exact hv (j+1) (by omega) _
  obtain ⟨z,hz,hb⟩ := fill S d h hh b db cb
  refine ⟨_, pull_rel r hz, ?_⟩
  intro U hu
  obtain ⟨i,hi,hu'⟩ := hu.missing
  let j := r i
  have uj : U ⊆ F j.val := by
    have ep : p j.val = j := Fin.ext (Nat.min_eq_left (by omega))
    unfold F
    rw [ep, show e j = i from er i hi]
    exact Finset.subset_erase.mpr ⟨hu.2.1,hu'⟩
  refine Agree.trans ?_ (coh hu (hF j.val) uj).symm
  intro Y _ f hf
  have neq (y) : (r ∘ f) y ≠ j := by
    intro eq
    have ei : f y = i := (er _ (hu.2.1 (hf y))).symm.trans
      ((congrArg e eq).trans (er i hi))
    exact hu' (ei ▸ (show f y ∈ U from hf y))
  obtain ⟨g,hg⟩ := factor_skip (r ∘ f) j neq
  have eg : v j.val ∘ g = f := by
    unfold v
    rw [Function.comp_assoc,hg]
    exact funext fun y => er _ (hu.2.1 (hf y))
  rw [pull_comp, ← hg, ← pull_comp, hb j.val (by omega)]
  unfold b
  rw [pull_comp, eg]

end
end XG.Grid
