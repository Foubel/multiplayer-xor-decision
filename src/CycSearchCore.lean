import CycSearchBound
import CycSearchWord
import CycSearchPaint

/-!
A dovetail with no run-time evaluation of the dimension bound. At stage
d the negative list search precedes the search for a positive model of
dimension d. Termination follows from existence of one of the certificates.
-/

namespace XG.Cyclic.Code
open Wire (Word)

namespace Check

def Stop (r : Raw) (d : ℕ) : Prop :=
  (reject r d).isSome = true ∨ (Visit.atSize r d).isSome = true

instance (r : Raw) (d : ℕ) : Decidable (Stop r d) := by
  unfold Stop
  infer_instance

theorem halts (r : Raw) (h : OK r) : ∃ d, Stop r d := by
  let : NeZero (modulus r) := nz r h
  by_cases hv : Valid (table r h) (target r)
  · obtain ⟨d,_,hd⟩ := (bounded_witness _ _).mp hv
    exact ⟨d,.inr ((Visit.atSize_spec r h d).mpr hd)⟩
  · obtain ⟨l,hl⟩ := (negative_exists r h).mpr hv
    exact ⟨_,.inl (reject_complete hl)⟩

def first (r : Raw) (h : OK r) : ℕ := Nat.find (halts r h)

theorem stop_first (r : Raw) (h : OK r) : Stop r (first r h) :=
  Nat.find_spec (halts r h)

theorem first_le {r : Raw} (h : OK r) {d : ℕ} (hd : Stop r d) : first r h ≤ d :=
  Nat.find_min' (halts r h) hd

theorem reject_iff (r : Raw) (h : OK r) :
    (reject r (first r h)).isSome = true ↔ ¬Valid (table r h) (target r) := by
  let : NeZero (modulus r) := nz r h
  constructor
  · intro hn
    obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp hn
    exact (negative_exists r h).mp ⟨l,(reject_sound hl).2⟩
  · intro hn
    exact (stop_first r h).resolve_right (fun hs =>
      hn (witness_valid _ _ ((Visit.atSize_spec r h _).mp hs)))

theorem first_valid (r : Raw) (h : OK r) (hv : Valid (table r h) (target r)) :
    Witness (table r h) (target r) (first r h) :=
  (Visit.atSize_spec r h _).mp ((stop_first r h).resolve_left (fun hn => (reject_iff r h).mp hn hv))

theorem first_positive_model (r : Raw) (h : OK r) {w : Model} (hw : construct r = some w) :
    Visit.atSize r (first r h) = some w := by
  let : NeZero (modulus r) := nz r h
  have hp := (construct_sound hw).2.2
  have hm := of_positive r h w hp
  have hv := witness_valid _ _ hm
  have hl : first r h ≤ w.1 := first_le h (.inr ((Visit.atSize_spec r h _).mpr hm))
  have hu := construct_minimal hw h (first_valid r h hv)
  rw [le_antisymm hl hu,Visit.atSize_eq]
  exact construct_at hw

end Check

/-- Produce the first positive certificate, or return no model on a
refutation or a malformed input. No dimension bound is an input. -/
def extract (r : Raw) : Option Model :=
  if h : OK r then
    let d := Check.first r h
    if (Check.reject r d).isSome then none else Visit.atSize r d
  else none

/-- Produce an explicit refutation word on well-formed negative inputs. -/
def refutation (r : Raw) : Option Word :=
  if h : OK r then Check.reject r (Check.first r h) else none

theorem extract_eq (r : Raw) : extract r = construct r := by
  by_cases h : OK r
  · let : NeZero (modulus r) := nz r h
    rw [extract,dite_eq_left h]
    cases hw : construct r with
    | none =>
      have hn : ¬ Valid (table r h) (target r) := by
        intro hv
        have ha : (construct r).isSome = true :=
          (construct_valid r h).mpr hv
        rw [hw] at ha
        contradiction
      exact ite_eq_left ((Check.reject_iff r h).mpr hn)
    | some w =>
      have hv := witness_valid _ _ (of_positive r h w (construct_sound hw).2.2)
      have hn := mt (Check.reject_iff r h).mp (not_not.mpr hv)
      exact (ite_eq_right hn).trans (Check.first_positive_model r h hw)
  · rw [extract,dite_eq_right h,construct,ite_eq_right h]

theorem primrec_extract : Primrec extract :=
  primrec_construct.of_eq (fun r => (extract_eq r).symm)

def decideRaw (r : Raw) : Bool := (extract r).isSome

theorem raw_primrec : Primrec decideRaw := Primrec.option_isSome.comp primrec_extract

theorem raw_valid (r : Raw) (h : OK r) : decideRaw r = true ↔ Valid (table r h) (target r) := by
  rw [decideRaw,extract_eq,construct_valid r h]

theorem raw_spec (r : Raw) : decideRaw r = true ↔ ∃ h : OK r, Valid (table r h) (target r) := by
  rw [decideRaw,extract_eq,construct_iff]

theorem extract_isSome (r : Raw) : (extract r).isSome = decideRaw r := by
  rfl

theorem refutation_sound {r : Raw} {l : Word} (hl : refutation r = some l) :
    OK r ∧ Negative r l := by
  unfold refutation at hl
  split at hl
  · exact ⟨by assumption,(Check.reject_sound hl).2⟩
  · contradiction

theorem refutation_iff (r : Raw) : (refutation r).isSome = true ↔
    OK r ∧ decideRaw r = false := by
  by_cases h : OK r
  · rw [refutation,dite_eq_left h,Check.reject_iff,and_iff_right h,Bool.eq_false_iff]
    exact not_congr (raw_valid r h).symm
  · simp [refutation,h]

end XG.Cyclic.Code


