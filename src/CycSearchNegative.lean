import CycSearchCore

/-!
The negative output is a shortest refutation word. Its search is
computable by unbounded minimization with a primitive recursive stage
and has a primitive recursive verifier.
-/

namespace XG.Cyclic.Code
open Wire (Word)

theorem refutation_minimal {r : Raw} {l : Word} (hl : refutation r = some l)
    {v : Word} (hv : Negative r v) : l.length ≤ v.length := by
  have hr := (refutation_sound hl).1
  rw [refutation,dite_eq_left hr] at hl
  have h₁ := (Check.reject_sound hl).1
  have h₂ : Check.first r hr ≤ (v.length+1)/2 := Check.first_le hr (.inl (Check.reject_complete hv))
  by_contra! h
  have he : v.length = 2*Check.first r hr-1 := by omega
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (Check.wordAt_complete hv)
  have he' := (Check.wordAt_sound ha).1
  rw [Check.reject,← he,ha] at hl
  have : a = l := Option.some.inj hl
  subst a
  omega

namespace Check

def totalStage (r : Raw) : ℕ := if h : OK r then first r h else 0

def test (r : Raw) (d : ℕ) : Bool :=
  if OK r then decide (Stop r d) else true

open Primrec

theorem stopP : PrimrecRel Stop :=
  .or (Primrec.eq.comp (option_isSome.comp (rejectP.comp fst snd)) (const true))
      (Primrec.eq.comp (option_isSome.comp (Visit.atSizeP.comp fst snd)) (const true))

theorem testP : Primrec₂ test := by
  unfold Primrec₂ test
  exact Primrec.ite (PR.okP.comp fst) (stopP.decide.comp fst snd) (const true)

theorem stage_computable : Computable totalStage := by
  apply (Partrec.rfind (p := fun r d => Part.some (test r d)) testP.to_comp).of_eq_tot
  intro r
  apply (Nat.mem_rfind (p := fun d => Part.some (test r d))).mpr
  by_cases h : OK r
  · rw [totalStage,dite_eq_left h]
    constructor
    · simp [test,h,stop_first r h]
    · intro m hm
      have hn : ¬Stop r m := fun e => (Nat.not_le_of_lt hm) (first_le h e)
      simp [test,h,hn]
  · simp [totalStage,h,test]

theorem queryP : Primrec₂ fun r d => if OK r then reject r d else none := by
  unfold Primrec₂
  exact Primrec.ite (PR.okP.comp fst) (rejectP.comp fst snd) (const none)

end Check

theorem computable_refutation : Computable refutation := by
  refine (Check.queryP.to_comp.comp Computable.id Check.stage_computable).of_eq ?_
  intro r
  by_cases h : OK r <;> simp [Check.totalStage,refutation,h]

theorem negative_spec (r : Raw) :
    (OK r ∧ decideRaw r = false) ↔
      ∃ l, refutation r = some l ∧ Negative r l ∧ ∀ v, Negative r v → l.length ≤ v.length := by
  rw [← refutation_iff,Option.isSome_iff_exists]
  exact ⟨fun ⟨l,h⟩ => ⟨l,h,(refutation_sound h).2,fun _ => refutation_minimal h⟩,
    fun ⟨l,h,_⟩ => ⟨l,h⟩⟩

end XG.Cyclic.Code


