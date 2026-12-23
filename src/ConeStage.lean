import ConeCost
import ConeMove

/-! Invariant du §9. Un seul passage par S porte toutes les conditions de
profondeur antérieures, y compris au cours des incréments du bloc courant. -/
namespace XG.Grid
noncomputable section

variable {k m n : ℕ} {q : Table k m n} {r b ℓ : ℕ} {v : Vertices k m} {α : Board q}
variable {M S : Finset (Fin k)} {L : List (Finset (Fin k))}

def Done (r : ℕ) (L : List (Finset (Fin k))) (P : Finset (Fin k)) : Prop :=
  r ≤ P.card ∧ P ∉ L

/-- Profondeurs relatives conservées pour les blocs déjà exécutés. -/
def Saved (q : Table k m n) (r : ℕ) (L : List (Finset (Fin k))) (b : ℕ)
    (S : Finset (Fin k)) (z : G q (Fin k)) : Prop :=
  ∀ P, Done r L P → S ⊆ P → z ∈ rel q S P (Fin k) b

/-- Condition intermédiaire pendant le traitement de la tête de la liste. -/
def Raising (q : Table k m n) (r : ℕ) (L : List (Finset (Fin k))) (M : Finset (Fin k))
    (ℓ b : ℕ) (S : Finset (Fin k)) (z : G q (Fin k)) : Prop :=
  Saved q r (M :: L) b S z ∧ (S ⊆ M → z ∈ rel q S M (Fin k) ℓ)

structure Order (r : ℕ) (M : Finset (Fin k)) (L : List (Finset (Fin k))) : Prop where
  large : r ≤ M.card
  old : ∀ P, Done r (M::L) P → ¬P ⊆ M
  adjacent : ∀ i, i ∉ M → Done r (M::L) (insert i M)

variable [NeZero k]

/-- Toutes les propriétés J sur différentes faces sont vérifiées par le même P. -/
def Stage (v : Vertices k m) (r b : ℕ) (J : Finset (Fin k) → G q (Fin k) → Prop) : Prop :=
  ∃ σ : Board q, Skeleton r b v σ ∧ ∀ S : Finset (Fin k), S.card = r →
    ∃ P : Movie q, Passage S b v σ P ∧ ∀ U, Face S U → J S (endpoint P U)

theorem Stage.begin_block (a : Aux v α) (hr : 3 ≤ r)
    (st : Stage v r b (Saved q r (M::L) b)) :
    Stage v r b (Raising q r L M 1 b) := by
  obtain ⟨σ,sk,h⟩ := st
  refine ⟨σ,sk,?_⟩
  intro S hs
  obtain ⟨P,p,hP⟩ := h S hs
  refine ⟨P,p,fun U hu => ⟨hP U hu,?_⟩⟩
  intro sub
  rw [rel_one]
  exact K_A sub (p.endpoint_ker a sk hs (by omega) hu)

theorem Stage.finish_block (st : Stage v r b (Raising q r L M b b)) :
    Stage v r b (Saved q r L b) := by
  obtain ⟨σ,sk,h⟩ := st
  refine ⟨σ,sk,?_⟩
  intro S hs
  obtain ⟨P,p,hP⟩ := h S hs
  refine ⟨P,p,?_⟩
  intro U hu T ht sub
  by_cases e : T = M
  · subst T
    exact (hP U hu).2 sub
  · exact (hP U hu).1 T ⟨ht.1,by simpa [e] using ht.2⟩ sub

theorem Stage.tick (a : Aux v α) (hr : 3 ≤ r) (o : Order r M L)
    (C : Correction q M b) (hℓ : 1 ≤ ℓ)
    (st : Stage v r (price M ℓ b) (Raising q r L M ℓ (price M ℓ b))) :
    Stage v r b (Raising q r L M (ℓ+1) b) := by
  obtain ⟨σ,sk,h⟩ := st
  obtain ⟨β,ext⟩ := extend_correction C (sk.residual a)
  have d := price_ge M hℓ b
  refine ⟨_, sk.modify a ext (by omega) d,?_⟩
  intro S hs
  obtain ⟨P,p,hP⟩ := h S hs
  by_cases inc : S ⊆ M
  · obtain ⟨Q,p',e⟩ := p.inside a sk hs (by omega) ext inc d
    refine ⟨Q,p',?_⟩
    intro U hu
    have old := (hP U hu).1
    rw [e U hu]
    refine ⟨?_,fun _ => ?_⟩
    · intro T ht sub
      have hk := K_A inc (p.endpoint_ker a sk hs (by omega) hu)
      have prot := C.protect _ S T inc sub (o.old T ht) (Subgroup.inv_mem _ hk)
      exact Subgroup.mul_mem _ prot (rel_anti d (old T ht sub))
    · exact C.raise _ S ℓ inc hℓ ((hP U hu).2 inc) (p.endpoint_lv hu).2
        (fun i hi => old _ (o.adjacent i hi)
          (Finset.Subset.trans inc (Finset.subset_insert i M)))
  · obtain ⟨Q,p',e⟩ := p.outside a sk hs (by omega) ext inc d
    refine ⟨Q,p',?_⟩
    intro U hu
    rw [e]
    exact ⟨fun T ht sub => rel_anti d ((hP U hu).1 T ht sub),fun h => (inc h).elim⟩

theorem Stage.ticks (a : Aux v α) (corr : HasCorrections q) (hr : 3 ≤ r)
    (o : Order r M L) (hb : 2 ≤ b) (d : ℕ) (hℓ : 1 ≤ ℓ)
    (st : Stage v r (Grid.ticks M d ℓ b) (Raising q r L M ℓ (Grid.ticks M d ℓ b))) :
    Stage v r b (Raising q r L M (ℓ+d) b) := by
  induction d generalizing ℓ with
  | zero => exact st
  | succ d ih =>
    have hh := Nat.le_trans hb (ticks_ge M d (show 1 ≤ ℓ+1 by omega) b)
    obtain ⟨C⟩ := corr M (hr.trans o.large) _ hh
    rw [Grid.ticks] at st
    rw [show ℓ + (d+1) = ℓ+1+d by omega]
    exact ih (by omega) (st.tick a hr o C hℓ)

theorem Stage.block (a : Aux v α) (corr : HasCorrections q) (hr : 3 ≤ r)
    (o : Order r M L) (hb : 2 ≤ b)
    (st : Stage v r (blockCost M b) (Saved q r (M::L) (blockCost M b))) :
    Stage v r b (Saved q r L b) := by
  have fin := Stage.ticks a corr hr o hb (b-1) (le_refl 1) (st.begin_block a hr)
  rw [show 1+(b-1)=b by omega] at fin
  exact fin.finish_block

end
end XG.Grid
