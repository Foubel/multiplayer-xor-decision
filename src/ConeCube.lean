import ConeBoxes

/-! Les indices du §7. Une cellule (U,V) occupe dans le cube ambiant les
sommets de U avec les temps hors V fixés à zéro. Les faces à temps zéro et les
restrictions de sommets sont donc toutes prises dans le même ordre partiel. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {M S T U V : Finset (Fin k)} {r b : ℕ}

def Small (r : ℕ) (U : Finset (Fin k)) : Prop := U.Nonempty ∧ U.card < r

def Need (M : Finset (Fin k)) (r : ℕ) (U : Finset (Fin k)) : Prop :=
  U.Nonempty ∧ U.card ≤ r ∧ (U ⊆ M → U.card < r)

theorem Small.need (h : Small r U) : Need M r U := ⟨h.1, h.2.le, fun _ => h.2⟩

theorem Need.down (h : Need M r U) (v : V.Nonempty) (s : V ⊆ U) : Need M r V := by
  have hc := Finset.card_le_card s
  refine ⟨v,hc.trans h.2.1,?_⟩
  intro p
  rcases Nat.eq_or_lt_of_le hc with e | lt
  · have eq := Finset.eq_of_subset_of_card_le s e.ge
    subst V
    exact h.2.2 p
  · exact lt.trans_le h.2.1

theorem Need.small (h : Need M r U) (p : U ⊆ M) : Small r U := ⟨h.1,h.2.2 p⟩

/-- La correction construite sur toutes les parties requises. -/
structure Extended [NeZero k] (C : Correction q M b) (r : ℕ) (δ β : Board q) : Prop where
  lv : ∀ U, Need M r U → β U ∈ level q U (Fin k) (b+1)
  coh : Coherent id (Need M r) β
  inside : ∀ U, Need M r U → U ⊆ M → β U = C.C start (δ U)
  outside : ∀ U, Need M r U → Disjoint U M → β U = 1

namespace Cube
abbrev Pair (k : ℕ) := Finset (Fin k) × Finset (Fin k)
abbrev World (k : ℕ) := Fin k × (Fin k → Bool)
abbrev Data (q : Table k m n) := Pair k → G q (World k)

def size (p : Pair k) := p.1.card + p.2.card
def mask (p : Pair k) (w : World k) : Prop :=
  w.1 ∈ p.1 ∧ ∀ i, i ∉ p.2 → w.2 i = false

structure Good (M : Finset (Fin k)) (r : ℕ) (p : Pair k) : Prop where
  req : Need M r p.1
  off : ∀ i ∈ p.2, i ∉ M
  cover : ∀ i ∈ p.1, i ∉ M → i ∈ p.2

variable {p a c : Pair k}

theorem size_mono (h : a ≤ p) : size a ≤ size p :=
  Nat.add_le_add (Finset.card_le_card h.1) (Finset.card_le_card h.2)

theorem size_eq (h : a ≤ p) (e : size p ≤ size a) : a = p := by
  have h₁ := Finset.card_le_card h.1
  have h₂ := Finset.card_le_card h.2
  unfold size at e
  exact Prod.ext (Finset.eq_of_subset_of_card_le h.1 (by omega))
    (Finset.eq_of_subset_of_card_le h.2 (by omega))

theorem mask_mono (h : a ≤ p) {w} (hw : mask a w) : mask p w :=
  ⟨h.1 hw.1, fun i hi => hw.2 i (fun e => hi (h.2 e))⟩

theorem mask_inf {w} (ha : mask a w) (hc : mask c w) : mask (a ⊓ c) w := by
  refine ⟨Finset.mem_inter.mpr ⟨ha.1,hc.1⟩, ?_⟩
  intro i hi
  by_cases e : i ∈ a.2
  · exact hc.2 i (fun h => hi (Finset.mem_inter.mpr ⟨e,h⟩))
  · exact ha.2 i e

theorem Good.inf (ha : Good M r a) (hc : Good M r c) (hn : (a.1 ∩ c.1).Nonempty) :
    Good M r (a ⊓ c) where
  req := ha.req.down hn Finset.inter_subset_left
  off i hi := ha.off i (Finset.mem_inter.mp hi).1
  cover i hi e := Finset.mem_inter.mpr
    ⟨ha.cover i (Finset.mem_inter.mp hi).1 e, hc.cover i (Finset.mem_inter.mp hi).2 e⟩

theorem Good.enlarge (h : Good M r a) (i : Fin k) (hi : i ∉ M) :
    Good M r (a.1, insert i a.2) where
  req := h.req
  off j hj := by
    rcases Finset.mem_insert.mp hj with rfl | e
    · exact hi
    · exact h.off j e
  cover j hj e := Finset.mem_insert_of_mem (h.cover j hj e)

/-- Coordonnée temporelle d'une couleur active. -/
def time (p : Pair k) (i : Fin k) (w : World k) : Bool :=
  if i ∈ p.2 then w.2 i else false

theorem time_eq {i : Fin k} {w} (h : mask p w) : time p i w = w.2 i := by
  unfold time
  split
  · rfl
  · exact (h.2 _ ‹_›).symm

def floor (k : ℕ) (i : Fin k) : World k := (i,fun _ => false)

theorem time_floor (p : Pair k) :
    (fun i => time p i ∘ floor k) = start := by
  funext i x
  simp [time, floor, start]

def minimal (M U : Finset (Fin k)) : Pair k := (U,U \ M)

theorem minimal_good (h : Need M r U) : Good M r (minimal M U) where
  req := h
  off _ hi := (Finset.mem_sdiff.mp hi).2
  cover _ hi hn := Finset.mem_sdiff.mpr ⟨hi,hn⟩

theorem minimal_mono (h : U ⊆ V) : minimal M U ≤ minimal M V := by
  refine ⟨h,?_⟩
  intro i hi
  exact Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩

theorem minimal_mask {i : Fin k} (h : i ∈ U) : mask (minimal M U) (floor k i) :=
  ⟨h,fun _ _ => rfl⟩

theorem size_bound (p : Pair k) : size p ≤ k+k := by
  exact Nat.add_le_add (by simpa using Finset.card_le_univ p.1)
    (by simpa using Finset.card_le_univ p.2)

variable [NeZero k] (C : Correction q M b) (δ : Board q)

/-- Prescription sur les parties entièrement dans le bloc. -/
def preset (p : Pair k) := C.C (time p) (pull q Prod.fst (δ p.1))

/-- Les contraintes d'une cellule y compris les faces à temps un. -/
structure Valid (p : Pair k) (z : G q (World k)) : Prop where
  lv : z ∈ level q (p.1 ∪ p.2) (World k) (b+1)
  top : ∀ i ∈ p.2, Agree (fun w => mask p w ∧ w.2 i = true) z 1
  inside : p.1 ⊆ M → z = preset C δ p
  outside : Disjoint p.1 M → z = 1

structure Partial (r t : ℕ) (f : Data q) : Prop where
  val : ∀ p : Pair k, Good M r p → size p ≤ t → Valid C δ p (f p)
  cmp : ∀ a p : Pair k, Good M r a → Good M r p → a ≤ p → size p ≤ t →
    Agree (mask a) (f a) (f p)

variable {C δ} {t : ℕ} {f : Data q}

theorem Partial.inter (u : Partial C δ r t f)
    (ha : Good M r a) (hc : Good M r c) (sa : size a ≤ t) (sc : size c ≤ t) :
    Agree (fun w => mask a w ∧ mask c w) (f a) (f c) := by
  intro Y inst g hg
  have hn : (a.1 ∩ c.1).Nonempty :=
    ⟨_, Finset.mem_inter.mpr ⟨(hg (Classical.choice inst)).1.1,(hg _).2.1⟩⟩
  have h := ha.inf hc hn
  have m (y) := mask_inf (hg y).1 (hg y).2
  exact (u.cmp _ _ h ha inf_le_left sa g m).symm.trans (u.cmp _ _ h hc inf_le_right sc g m)

end Cube
end
end XG.Grid
