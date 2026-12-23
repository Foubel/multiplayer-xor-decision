import BWHCancelWire
import SizeExtractNegative

/-! The computable negative search returns a shortest refutation even
among unsigned clause lists. Erasing signs does not change the order,
the multiplicities or the length of the list. -/
namespace XG.BWH
open Cayley.Word

variable {k m n : ℕ}

/-- Drop the sign field of each letter in the word actually returned. -/
def unsigned (r : Wire.Raw) : Option (List ℕ) :=
  (Size.refutation r).map (List.map Prod.fst)

theorem computable_unsigned : Computable unsigned := by
  apply Computable.option_map Size.computable_refutation
  exact (Primrec.list_map Primrec.snd (Primrec.fst.comp Primrec.snd).to₂).to_comp.to₂

theorem unsigned_isSome (r : Wire.Raw) :
    (unsigned r).isSome = true ↔ Wire.OK r ∧ Wire.decideRaw r = false := by
  rw [unsigned, Option.isSome_map, Size.refutation_iff]

theorem unsigned_minimal {r : Wire.Raw} {l : List ℕ} (h : unsigned r = some l) :
    Checks r l ∧ ∀ v, Checks r v → l.length ≤ v.length := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hr,hn⟩ := Size.refutation_sound hu
  refine ⟨(checks_iff r hr _).mpr (of_negative r hr hn), fun v hv => ?_⟩
  have hm := Size.refutation_minimal hu hv.2
  rwa [List.length_map, ← length_orient true v]

variable (q : Table k m n) (t : Targets m)

theorem refutation_isSome :
    (Size.refutation (Wire.pack q t)).isSome = true ↔ ¬ Valid q t := by
  rw [Size.refutation_iff, and_iff_right (Wire.pack_ok q t),
    Bool.eq_false_iff, ne_eq, Wire.raw_valid]

theorem refutation_pack {u : Wire.Word} (hu : Size.refutation (Wire.pack q t) = some u) :
    ∃ l : List (Fin m), l.map Fin.val = u.map Prod.fst ∧ l.length = u.length ∧
      Refutes q t l ∧ ∀ v, Refutes q t v → l.length ≤ v.length := by
  have h : unsigned (Wire.pack q t) = some (u.map Prod.fst) := by
    rw [unsigned, hu]
    rfl
  obtain ⟨hc,hm⟩ := unsigned_minimal h
  obtain ⟨l,hl,hr⟩ := (checks_pack q t _).mp hc
  refine ⟨l, hl, by simpa only [List.length_map] using congrArg List.length hl,
    hr, fun v hv => ?_⟩
  have hmin := hm (v.map Fin.val) ((checks_pack q t _).mpr ⟨v,rfl,hv⟩)
  rwa [←hl, List.length_map, List.length_map] at hmin

/-- A direct specification on typed tables and natural-number outputs.
The unsigned word is read off the same certificate returned by the search. -/
theorem shortest_refutation :
    ¬ Valid q t ↔ ∃ l : List (Fin m),
      unsigned (Wire.pack q t) = some (l.map Fin.val) ∧
      Refutes q t l ∧ ∀ v, Refutes q t v → l.length ≤ v.length := by
  constructor
  · intro hn
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp ((refutation_isSome q t).mpr hn)
    obtain ⟨l,hl,_,hr,hm⟩ := refutation_pack q t hu
    exact ⟨l, by rw [unsigned, hu, hl]; rfl, hr, hm⟩
  · rintro ⟨l,_,hr,_⟩
    exact (invalid_iff q t).mpr ⟨l,hr⟩

#print axioms computable_unsigned
#print axioms unsigned_minimal
#print axioms refutation_pack
#print axioms shortest_refutation

end XG.BWH
