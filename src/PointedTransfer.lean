import PointedTransport

/-!
Les deux conventions sont équivalentes seuil par seuil. La preuve
de l'égalité des réseaux se transporte séparément de celle du relèvement.
-/

namespace XG.Pointed
noncomputable section

variable {N : ℕ → ℕ → ℕ}

/-- Transport du relèvement, en conservant toutes les lectures. -/
theorem lifts_of_numbered (h : XG.Lifts N) : Lifts N := by
  refine ⟨h.1, ?_⟩
  intro k E B _ _ q t ht w hw
  obtain ⟨m, ⟨a⟩⟩ := finite_index (Option E)
  obtain ⟨n, ⟨b⟩⟩ := finite_index (Option (Sigma B))
  obtain ⟨v, hv, he⟩ := h.2 (numbered q a b) t ht (encode a w) (encode_deep q a b hw)
  refine ⟨erase a v, deep_map _ hv, fun i => ?_⟩
  rw [backward q a b, he i, ← backward, erase_encode]

/-- Les exposants conservés par le retour sont les coordonnées des
générateurs distincts de l'origine. -/
theorem lattices_of_numbered (h : XG.LatticeEquality N) : LatticeEquality N := by
  intro k E B _ _ _ q
  obtain ⟨m, ⟨a⟩⟩ := finite_index (Option E)
  obtain ⟨n, ⟨b⟩⟩ := finite_index (Option (Sigma B))
  ext u
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, exact_deep _ hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hu : (exponents _ (encode a w)).toAdd ∈ XG.lattice (XG.exactWord (numbered q a b)) := by
      rw [h (numbered q a b)]
      exact ⟨_, encode_deep q a b hw, rfl⟩
    obtain ⟨v, hv, he⟩ := hu
    refine ⟨erase a v, erase_exact q a b hv, ?_⟩
    funext e
    rw [erase_count, he, ← erase_count, erase_encode]

variable {k m n : ℕ}

/-- Sens inverse, toutes les questions de la table ordinaire sont conservées. -/
def full (q : XG.Table k m n) : Table k (Fin m) (fun _ => Fin n) :=
  fun i e => some (q i e)

@[simp] theorem read_full (q : XG.Table k m n) (i : Fin k) :
    read (full q) i = FreeGroup.map (q i) := by
  apply FreeGroup.ext_hom
  intro e
  rw [read_of, FreeGroup.map.of]
  rfl

theorem deep_full (q : XG.Table k m n) (s : ℕ) :
    deepWord (full q) s = XG.deepWord q s := by
  funext w
  simp only [deepWord, XG.deepWord, read_full]

theorem exact_full (q : XG.Table k m n) :
    exactWord (full q) = XG.exactWord q := by
  funext w
  simp only [exactWord, XG.exactWord, read_full]

theorem lifts_iff : Lifts N ↔ XG.Lifts N := by
  refine ⟨fun h => ⟨h.1, ?_⟩, lifts_of_numbered⟩
  intro k m n q t ht w hw
  have r := h.2 (full q) t ht w
  rw [deep_full] at r
  simpa only [read_full] using r hw

theorem lattices_iff : LatticeEquality N ↔ XG.LatticeEquality N := by
  refine ⟨?_, lattices_of_numbered⟩
  intro h k m n q
  have e := h (full q)
  rw [deep_full, exact_full] at e
  exact e

end
end XG.Pointed

