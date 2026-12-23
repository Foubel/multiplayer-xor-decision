import LiftBook
import LiftBookPR
import LiftOptimal

/-! A total decision on all signed input words, with no promise.
At stage d run the length-d positive test and check one possible
finite multiplication-table certificate of code d. -/
namespace XG.LiftRun.Race
open Book
variable (a : Raw)

def reject (d : ℕ) : Bool :=
  Option.casesOn (canonical d) false fun y => decide (Test a y)

open Primrec in
theorem rejectP : Primrec₂ reject := by
  unfold Primrec₂ reject
  apply option_casesOn (o := fun z : Raw × ℕ => canonical (α := Booklet) z.2)
    (g := fun z y => decide (Test z.1 y)) (primrec_canonical.comp snd) (const false)
  exact (testP.comp (fst.comp fst) snd).decide.to₂

theorem reject_iff (d : ℕ) :
    reject a d = true ↔ ∃ y : Booklet, Encodable.encode y = d ∧ Test a y := by
  constructor
  · intro h
    unfold reject at h
    cases e : canonical (α := Booklet) d with
    | none => rw [e] at h; contradiction
    | some y =>
      rw [e] at h
      exact ⟨y,(canonical_iff _ _).mp e,of_decide_eq_true h⟩
  · rintro ⟨y,hy,ht⟩
    rw [reject,(canonical_iff _ _).mpr hy]
    exact decide_eq_true ht

theorem negative (ha : OK a) : (¬ Has a) ↔ ∃ d, reject a d = true := by
  rw [on_raw _ ha]
  exact ⟨fun ⟨y,hy⟩ => ⟨_,(reject_iff _ _).mpr ⟨y,rfl,hy⟩⟩,fun ⟨d,hd⟩ =>
    let ⟨y,_,hy⟩ := (reject_iff _ _).mp hd; ⟨y,hy⟩⟩

def Stop (d : ℕ) := ¬ OK a ∨ (stage a d).isSome = true ∨ reject a d = true

instance (d : ℕ) : Decidable (Stop a d) := by unfold Stop; infer_instance

open Primrec in
theorem stopP : PrimrecRel Stop := by
  change PrimrecPred (fun z : Raw × ℕ => Stop z.1 z.2)
  exact .or (PR.okP.comp fst).not (.or
    (Primrec.eq.comp (option_isSome.comp primrec_stage) (const true))
    (Primrec.eq.comp rejectP (const true)))

theorem reaches : ∃ d, Stop a d := by
  by_cases ha : OK a
  · by_cases h : Has a
    · exact ⟨first a h,Or.inr (Or.inl (at_first a h))⟩
    obtain ⟨d,hd⟩ := (negative a ha).mp h
    exact ⟨d,Or.inr (Or.inr hd)⟩
  exact ⟨0,Or.inl ha⟩

def last : ℕ := Nat.find (reaches a)

theorem lastC : Computable last := by
  have H : Primrec₂ fun a d => decide (Stop a d) := stopP.decide.to₂
  apply (Partrec.rfind (p := fun a d => Part.some (decide (Stop a d))) H.to_comp).of_eq_tot
  intro r
  apply (Nat.mem_rfind (p := fun d => Part.some (decide (Stop r d)))).mpr
  constructor
  · exact Part.mem_some_iff.mpr (decide_eq_true (Nat.find_spec (reaches r))).symm
  · intro j hj
    have hn : ¬Stop r j := Nat.find_min (reaches r) hj
    simp [hn]

def liftWord : Option Wire.Word := stage a (last a)

theorem liftWordC : Computable liftWord :=
  primrec_stage.to_comp.comp Computable.id lastC

theorem last_eq (h : Has a) : last a = first a h := by
  apply le_antisymm (Nat.find_min' (reaches a) (.inr (.inl (at_first a h))))
  have ha := ((has_iff a).mp h).1
  rcases (show Stop a (last a) from Nat.find_spec (reaches a)) with hn | hp | hn
  · contradiction
  · exact Nat.find_min' h hp
  · exact ((negative a ha).mpr ⟨_,hn⟩ h).elim

theorem isSome_iff : (liftWord a).isSome = true ↔ Has a := by
  refine ⟨fun h => ⟨_,h⟩,fun h => ?_⟩
  rw [liftWord,last_eq a h,at_first]

theorem agrees :
    liftWord a = Allowed.extract (fun x => (liftWord x).isSome) (fun x => (isSome_iff x).mp) a := by
  by_cases h : Has a
  · rw [Allowed.extract,dite_eq_left ((isSome_iff a).mpr h)]
    exact (congrArg (stage a) (last_eq a h)).trans (seek_eq a h)
  · have hn := mt (isSome_iff a).mp h
    rw [Allowed.extract,dite_eq_right hn]
    exact Option.not_isSome_iff_eq_none.mp hn

theorem failure (h : OK a) (hn : liftWord a = none) :
    ∃ y : Booklet, Encodable.encode y = last a ∧ Test a y ∧
        ∀ z, Test a z → Encodable.encode y ≤ Encodable.encode z := by
  rcases (show Stop a (last a) from Nat.find_spec (reaches a)) with ha | hs | hr
  · contradiction
  · change (liftWord a).isSome = true at hs
    rw [hn] at hs
    contradiction
  obtain ⟨y,hy,ht⟩ := (reject_iff _ _).mp hr
  refine ⟨y,hy,ht,fun z hz => ?_⟩
  rw [hy]
  exact Nat.find_min' (reaches a) (.inr (.inr ((reject_iff _ _).mpr ⟨z,rfl,hz⟩)))

#print axioms liftWordC
#print axioms isSome_iff
#print axioms failure
end XG.LiftRun.Race
