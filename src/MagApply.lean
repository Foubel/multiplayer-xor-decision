import MagPass
import Pointed

/-! Composition of the dimension-subgroup identity with the integral lifting
theorem. The group in the output is the image with its own group law. -/
namespace XG.MW
noncomputable section
open XG.Pointed

def Identity : Prop :=
  ∀ (X : Type) (n : ℕ), delta (FreeGroup X) n = gamma (FreeGroup X) n

variable {k : ℕ} {E : Type} {B : Fin k → Type}
  [Finite E] [∀ i, Finite (B i)]

theorem word_with (h : Identity) (q : Pointed.Table k E B)
    (t : ℕ) (ht : 2 ≤ t) (w : FreeGroup E)
    (hw : ∀ i, read q i w ∈ gamma (FreeGroup (B i)) (Grid.bound k t)) :
    ∃ v ∈ gamma (FreeGroup E) t, ∀ i, read q i v = read q i w := by
  have hb : 0 < Grid.bound k t := lt_of_lt_of_le (by omega) (Pointed.lifting.1 k t ht)
  obtain ⟨v,hv,he⟩ := lift_word q t ht w
    (fun i => (delta_deep hb).mp (gamma_le_delta _ _ (hw i)))
  exact ⟨v,(h E t) ▸ (delta_deep (by omega : 0 < t)).mpr hv,he⟩

/-- This yields the full inclusion inside the image of the table,
even with a coordinatewise dimension condition in the premise. -/
theorem range_with (h : Identity) (q : Pointed.Table k E B) (t : ℕ) (ht : 2 ≤ t)
    (z : (allReads q).range) (hz : ∀ i, z.val i ∈ delta (FreeGroup (B i)) (Grid.bound k t)) :
    z ∈ gamma (allReads q).range t := by
  obtain ⟨w, hw⟩ := z.property
  have hc : ∀ i, read q i w ∈ gamma (FreeGroup (B i)) (Grid.bound k t) := by
    intro i
    change allReads q w i ∈ _
    rw [hw, ← h]
    exact hz i
  obtain ⟨v,hv,he⟩ := word_with h q t ht w hc
  have hj : (allReads q).rangeRestrict v = z :=
    Subtype.ext ((show allReads q v = allReads q w from funext he).trans hw)
  exact hj ▸ gamma_map (allReads q).rangeRestrict hv

/-- The order of quantifiers in Section 10, with the converse inclusion
at the same depth in the unforced direction. -/
def Cofinal (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ k t, 2 ≤ t → t ≤ f k t ∧
  ∀ (E : Type) (B : Fin k → Type) [Finite E] [∀ i, Finite (B i)]
    (q : Pointed.Table k E B),
    let H := (allReads q).range
    H ⊓ gamma (∀ i, FreeGroup (B i)) (f k t) ≤ (gamma H t).map H.subtype ∧
    (gamma H t).map H.subtype ≤ H ⊓ gamma (∀ i, FreeGroup (B i)) t

theorem cofinal_with (h : Identity) : Cofinal Grid.bound := by
  intro k t ht
  refine ⟨Pointed.lifting.1 k t ht,?_⟩
  intro E B _ _ q
  constructor
  · intro z hz
    refine ⟨⟨z,hz.1⟩,range_with h q t ht _ ?_,rfl⟩
    intro i
    let f : (∀ j, FreeGroup (B j)) →* FreeGroup (B i) :=
      ⟨⟨fun x => x i,rfl⟩,fun _ _ => rfl⟩
    exact delta_map f (gamma_le_delta _ _ hz.2)
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z.property, gamma_map _ hz⟩

theorem counts_with (h : Identity) [DecidableEq E] (q : Pointed.Table k E B) :
    Pointed.lattice (Pointed.exactWord q) =
      Pointed.lattice (fun w => ∀ i, read q i w ∈ gamma (FreeGroup (B i)) (Grid.bound k 2)) := by
  have hn : 0 < Grid.bound k 2 := lt_of_lt_of_le (by decide) (Pointed.lifting.1 k 2 le_rfl)
  rw [Pointed.latticeEquality q]
  congr 1
  funext w
  unfold Pointed.deepWord
  apply propext
  apply forall_congr'
  intro i
  rw [← h, delta_deep hn]

end
end XG.MW
