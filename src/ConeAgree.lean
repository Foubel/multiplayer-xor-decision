import ConeEdge

/-! Représentation des faces et des boîtes dans un ensemble ambiant.
Une égalité sur une partie se vérifie après toute réindexation d'image dans
cette partie, sans aucune condition en l'absence de points. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {X Y Z : Type}
variable {D E : X → Prop} {a b c d : G q X}

def Agree (D : X → Prop) (a b : G q X) : Prop :=
  ∀ ⦃Y : Type⦄ [Nonempty Y] (f : Y → X), (∀ y, D (f y)) → pull q f a = pull q f b

namespace Agree

theorem refl (a : G q X) : Agree D a a := fun _ _ _ _ => rfl
theorem of_eq (h : a = b) : Agree D a b := by subst b; exact refl _
theorem symm (h : Agree D a b) : Agree D b a := fun _ _ f hf => (h f hf).symm
theorem trans (h : Agree D a b) (g : Agree D b c) : Agree D a c :=
  fun _ _ f hf => (h f hf).trans (g f hf)
theorem mono (h : Agree D a b) (p : ∀ x, E x → D x) : Agree E a b :=
  fun _ _ f hf => h f (fun y => p _ (hf y))
theorem mul (h : Agree D a b) (g : Agree D c d) : Agree D (a*c) (b*d) := by
  intro Y _ f hf
  rw [map_mul, map_mul, h f hf, g f hf]
theorem inv (h : Agree D a b) : Agree D a⁻¹ b⁻¹ := by
  intro Y _ f hf
  rw [map_inv, map_inv, h f hf]

theorem reindex (h : Agree D a b) {F : Y → Prop} (f : Y → X)
    (hf : ∀ y, F y → D (f y)) : Agree F (pull q f a) (pull q f b) := by
  intro Z _ g hg
  rw [pull_comp, pull_comp]
  exact h _ (fun z => hf (g z) (hg z))

theorem at_point (h : Agree D a b) {x : X} (hx : D x) : vertex q x a = vertex q x b := by
  let f : Unit → X := fun _ => x
  have e := congrArg (vertex q ()) (h f (fun _ => hx))
  rw [vertex_pull, vertex_pull] at e
  exact e

theorem of_endos (h : ∀ f : X → X, (∀ x, D (f x)) → pull q f a = pull q f b) :
    Agree D a b := by
  classical
  intro Y inst f hf
  obtain ⟨y⟩ := inst
  let r (x : X) := if D x then x else f y
  have hr (x : X) : D (r x) := by
    unfold r
    split
    · assumption
    · exact hf y
  have e : r ∘ f = f := by funext z; simp [r, hf z]
  have hv := congrArg (pull q f) (h r hr)
  rwa [pull_comp, pull_comp, e] at hv

theorem apply_C [Nonempty X] {M : Finset (Fin k)} {s : ℕ} (h : Agree D a b)
    (C : Correction q M s) (ha : a ∈ A q M M X) (hb : b ∈ A q M M X)
    {t u : Fin k → X → Bool} (e : ∀ j x, D x → t j x = u j x) :
    Agree D (C.C t a) (C.C u b) := by
  intro Y _ f hf
  have et : (fun i => t i ∘ f) = fun i => u i ∘ f :=
    funext fun i => funext fun y => e i _ (hf y)
  rw [C.natural _ _ _ ha, C.natural _ _ _ hb, et, h f hf]

end Agree

abbrev Board (q : Table k m n) := Finset (Fin k) → G q (Fin k)
abbrev Movie (q : Table k m n) := Finset (Fin k) → G q (Fin k × Bool)

abbrev Over (U : Finset (Fin k)) := fun i : Fin k => i ∈ U
abbrev Box (U : Finset (Fin k)) := fun w : Fin k × Bool => w.1 ∈ U

/-- Une face propre non vide. -/
def Face (S U : Finset (Fin k)) : Prop := U.Nonempty ∧ U ⊆ S ∧ U.card < S.card

theorem Face.down {S U V : Finset (Fin k)} (h : Face S U)
    (e : V.Nonempty) (s : V ⊆ U) : Face S V :=
  ⟨e, Finset.Subset.trans s h.2.1, lt_of_le_of_lt (Finset.card_le_card s) h.2.2⟩

theorem Face.missing {S U : Finset (Fin k)} (h : Face S U) : ∃ i ∈ S, i ∉ U := by
  by_contra! h'
  exact (not_le_of_gt h.2.2) (Finset.card_le_card h')

/-- Cohérence sur une famille de parties non vides. Le premier argument permet
d'ignorer toutes les coordonnées de temps. -/
def Coherent (π : X → Fin k) (P : Finset (Fin k) → Prop)
    (a : Finset (Fin k) → G q X) : Prop :=
  ∀ ⦃U V⦄, P U → P V → U ⊆ V → Agree (fun x => π x ∈ U) (a U) (a V)

theorem Coherent.pair {π : X → Fin k} {P : Finset (Fin k) → Prop}
    {a : Finset (Fin k) → G q X} (h : Coherent π P a)
    (down : ∀ ⦃U V⦄, P U → V.Nonempty → V ⊆ U → P V)
    {U V} (hu : P U) (hv : P V) :
    Agree (fun x => π x ∈ U ∧ π x ∈ V) (a U) (a V) := by
  intro Y inst f hf
  have hn : (U ∩ V).Nonempty :=
    ⟨_, Finset.mem_inter.mpr (hf (Classical.choice inst))⟩
  have ht := down hu hn Finset.inter_subset_left
  have he (y) : π (f y) ∈ U ∩ V := Finset.mem_inter.mpr (hf y)
  exact (h ht hu Finset.inter_subset_left f he).symm.trans
    (h ht hv Finset.inter_subset_right f he)

def sectionAt (q : Table k m n) (t : Bool) :
    G q (X × Bool) →* G q X := pull q (fun x => (x,t))

theorem Agree.sectionAt {U : Finset (Fin k)} {z w : G q (Fin k × Bool)}
    (h : Agree (Box U) z w) (t : Bool) :
    Agree (Over U) (sectionAt q t z) (sectionAt q t w) :=
  h.reindex (F := Over U) (fun x => (x,t)) (fun _ hx => hx)

theorem Agree.of_point {x : X} (e : vertex q x a = vertex q x b) :
    Agree (fun t => t = x) a b := by
  intro Y _ f hf
  rw [show f = (fun _ => x) from funext hf, pull_at, pull_at]
  exact congrArg (const q Y) e

end
end XG.Grid
