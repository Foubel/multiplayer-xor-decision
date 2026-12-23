import ConeAgree
import Boites

/-! Lemme des boîtes dans une profondeur ambiante donnée, avec les axes
prescrits. L'image d'une partie non vide suffit à tester les contraintes. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {T U : Finset (Fin k)} {s t : ℕ}
variable {X Y ι : Type}

/-- Deux conditions simultanées sur une valeur de squelette. -/
def level (q : Table k m n) (T : Finset (Fin k)) (X : Type) (s : ℕ) : Subgroup (G q X) :=
  axis q T X ⊓ delta (G q X) s

theorem level_mono (h : T ⊆ U) (d : t ≤ s) : level q T X s ≤ level q U X t :=
  fun _ hx => ⟨axis_mono h hx.1, delta_anti d hx.2⟩

theorem level_anti (d : t ≤ s) : level q T X s ≤ level q T X t :=
  level_mono (Finset.Subset.refl _) d

theorem pull_level (f : Y → X) {x : G q X} (h : x ∈ level q T X s) :
    pull q f x ∈ level q T Y s :=
  ⟨pull_axis f h.1, delta_map (pull q f) h.2⟩

def boxAct (q : Table k m n) (T : Finset (Fin k)) (X : Type) (s : ℕ) :
    Boxes.Pull X (level q T (X × Bool) s) where
  act f := ((pull q f).comp (level q T (X × Bool) s).subtype).codRestrict _
    (fun z => pull_level f z.2)
  comp u v z := Subtype.ext (pull_comp q u v z.1)

/-- Passage des endomorphismes du prototype aux applications arbitraires. -/
theorem boxes [Fintype X] (I : Finset ι) (D : ι → X → Prop)
    (b : G q (X × Bool)) (v : ι → G q (X × Bool))
    (hb : b ∈ level q T (X × Bool) s)
    (hv : ∀ i ∈ I, v i ∈ level q T (X × Bool) s)
    (base : ∀ i ∈ I, Agree (fun w => D i w.1 ∧ w.2 = false) (v i) b)
    (comp : ∀ i ∈ I, ∀ j ∈ I, Agree (fun w => D i w.1 ∧ D j w.1) (v i) (v j)) :
    ∃ z ∈ level q T (X × Bool) s, Agree (fun w => w.2 = false) z b ∧
      ∀ i ∈ I, Agree (fun w => D i w.1) z (v i) := by
  classical
  by_cases hx : Nonempty X
  case neg =>
    refine ⟨b,hb,Agree.refl _, ?_⟩
    intro i _ Y inst f _
    exact (hx ⟨(f (Classical.choice inst)).1⟩).elim
  let V (i : ι) := Finset.univ.filter (D i)
  let a (i : ι) : level q T (X × Bool) s := if hi : i ∈ I then ⟨v i,hv i hi⟩ else 1
  have ea (i) (hi : i ∈ I) : (a i).1 = v i := by simp [a,hi]
  have eV (i) (f : Boxes.E X) : Boxes.onBox (V i) f ↔ ∀ w, D i (f w).1 := by
    simp [V, Boxes.onBox]
  have lo : ∀ i ∈ I, ∀ f, Boxes.onBox (V i) f → Boxes.bottom f →
      (boxAct q T X s).act f (a i) = (boxAct q T X s).act f ⟨b,hb⟩ := by
    intro i hi f d u
    apply Subtype.ext
    change pull q f (a i).1 = pull q f b
    rw [ea i hi]
    exact base i hi f (fun w => ⟨(eV i f).mp d w,u w⟩)
  have both : ∀ i ∈ I, ∀ j ∈ I, ∀ f, Boxes.onBox (V i) f → Boxes.onBox (V j) f →
      (boxAct q T X s).act f (a i) = (boxAct q T X s).act f (a j) := by
    intro i hi j hj f d u
    apply Subtype.ext
    change pull q f (a i).1 = pull q f (a j).1
    rw [ea i hi, ea j hj]
    exact comp i hi j hj f (fun w => ⟨(eV i f).mp d w,(eV j f).mp u w⟩)
  obtain ⟨z,h₀,hz⟩ := Boxes.extend (boxAct q T X s) I V ⟨b,hb⟩ a lo both
  refine ⟨z.1,z.2,Agree.of_endos ?_, ?_⟩
  · intro f d
    exact congrArg Subtype.val (h₀ f d)
  · intro i hi
    apply Agree.of_endos
    intro f d
    rw [← ea i hi]
    exact congrArg Subtype.val (hz i hi f ((eV i f).mpr d))

/-- Même extension dans des coordonnées adaptées à une direction du cube.
La section peut garder des coordonnées redondantes. -/
theorem boxes_split [Fintype Y] (I : Finset ι) (D : ι → X → Prop)
    (B : X → Prop) (b : G q X) (v : ι → G q X)
    (hb : b ∈ level q T X s) (hv : ∀ i ∈ I, v i ∈ level q T X s)
    (base : ∀ i ∈ I, Agree (fun x => D i x ∧ B x) (v i) b)
    (comp : ∀ i ∈ I, ∀ j ∈ I, Agree (fun x => D i x ∧ D j x) (v i) (v j))
    (p : Y × Bool → X) (r : X → Y × Bool) (pr : p ∘ r = id)
    (pb : ∀ w, w.2 = false → B (p w)) (rb : ∀ x, B x → (r x).2 = false)
    (E : ι → Y → Prop)
    (pe : ∀ i ∈ I, ∀ w, E i w.1 → D i (p w)) (re : ∀ i ∈ I, ∀ x, D i x → E i (r x).1) :
    ∃ z ∈ level q T X s, Agree B z b ∧ ∀ i ∈ I, Agree (D i) z (v i) := by
  obtain ⟨z,hz,h₀,hv'⟩ := boxes I E (pull q p b) (fun i => pull q p (v i))
    (pull_level p hb) (fun i hi => pull_level p (hv i hi))
    (fun i hi => (base i hi).reindex p (fun w h => ⟨pe i hi w h.1,pb w h.2⟩))
    (fun i hi j hj => (comp i hi j hj).reindex p
      (fun w h => ⟨pe i hi w h.1, pe j hj w h.2⟩))
  refine ⟨_, pull_level r hz, ?_, ?_⟩
  · simpa only [pull_comp,pr,pull_id] using h₀.reindex (F := B) r rb
  · intro i hi
    simpa only [pull_comp,pr,pull_id] using (hv' i hi).reindex (F := D i) r (re i hi)

end
end XG.Grid
