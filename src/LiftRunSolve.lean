import LiftRunCheck

/-! A total wrapper for raw inputs. A failure reports failure of
the promise test. It makes no claim that a lift cannot exist. -/
namespace XG.LiftRun
open Wire (Word erase)
variable (a : Raw)

def solve : Option Word :=
  if h : Promise a then some (seek a (promise_has a h)) else none

theorem solve_isSome : (solve a).isSome = true ↔ Promise a := by
  by_cases h : Promise a <;> simp [solve,h]

theorem solve_iff (v : Word) :
    solve a = some v ↔ Promise a ∧ search a = Part.some v := by
  by_cases h : Promise a
  · rw [solve,dite_eq_left h,and_iff_right h,search_eq a (promise_has a h)]
    simp
  · simp [solve,h]

theorem solve_sound {v : Word} (hv : solve a = some v) :
    Promise a ∧ Good a v ∧ ∀ u, Good a u → v.length ≤ u.length := by
  have hp := ((solve_iff a v).mp hv).1
  rw [solve,dite_eq_left hp] at hv
  rw [← Option.some.inj hv]
  exact ⟨hp,(seek_spec _ _).2⟩

namespace PR
open Primrec

def index : ℕ := if h : Promise a then first a (promise_has a h) else 0

def stop (d : ℕ) : Bool := if Promise a then (stage a d).isSome else true

theorem stopP : Primrec₂ stop := by
  unfold Primrec₂ stop
  exact Primrec.ite (promiseP.comp fst) (option_isSome.comp (primrec_stage.comp fst snd))
    (const true)

theorem indexC : Computable index := by
  apply (Partrec.rfind (p := fun a d => Part.some (stop a d)) stopP.to_comp).of_eq_tot
  intro r
  apply (Nat.mem_rfind (p := fun d => Part.some (stop r d))).mpr
  by_cases h : Promise r
  · rw [index,dite_eq_left h]
    constructor
    · simp [stop,h,at_first]
    · intro m hm
      simp [stop,h,before _ _ hm]
  · simp [index,h,stop]

theorem selectP : Primrec₂ fun a d => if Promise a then stage a d else none := by
  unfold Primrec₂
  exact Primrec.ite (promiseP.comp fst) (primrec_stage.comp fst snd) (const none)

end PR

theorem computable_solve : Computable solve := by
  refine (PR.selectP.to_comp.comp Computable.id PR.indexC).of_eq ?_
  intro r
  by_cases h : Promise r
  · simp [h,solve,PR.index,seek_eq]
  · simp [h,solve]

variable {k m n : ℕ} (q : Table k m n) (t : ℕ) (w : Letters m)

theorem solve_run (ht : 2 ≤ t) (hw : deepWord q (Grid.bound k t) (FreeGroup.mk w)) :
    solve (pack q t w) = some ((run q t w ht hw).map erase) :=
  (solve_iff _ _).mpr ⟨(promise_pack q t w ht).mpr hw,search_run q t w ht hw⟩

/-- On typed tables no proof arguments are needed here. -/
def checked : Option (Letters m) :=
  if ht : 2 ≤ t then
    if h : test (pack q t w) = true then some (run q t w ht ((test_spec q t w ht).mp h))
    else none
  else none

theorem checked_erase :
    (checked q t w).map (fun v => v.map erase) = solve (pack q t w) := by
  unfold checked
  split
  · rename_i ht
    split
    · rename_i h
      exact (solve_run q t w ht ((test_spec q t w ht).mp h)).symm
    · rename_i hn
      have h : ¬ Promise (pack q t w) := mt (test_iff _).mpr hn
      rw [solve,dite_eq_right h]
      rfl
  · rename_i ht
    have h : ¬ Promise (pack q t w) := fun hp => ht hp.1.1
    rw [solve,dite_eq_right h]
    rfl

theorem checked_isSome : (checked q t w).isSome = true ↔
    2 ≤ t ∧ deepWord q (Grid.bound k t) (FreeGroup.mk w) := by
  by_cases ht : 2 ≤ t
  · simp [checked,ht,test_spec q t w ht]
  · simp [checked,ht]

theorem checked_spec {v : Letters m} (h : checked q t w = some v) :
    Solves q t w v ∧ FreeGroup.reduce v = v ∧
    ∀ u, Solves q t w u → v.length ≤ u.length := by
  unfold checked at h
  split at h
  · rename_i ht
    split at h
    · rename_i hp
      rw [← Option.some.inj h]
      have hw := (test_spec q t w ht).mp hp
      obtain ⟨hs,hm⟩ := run_spec q t w ht hw
      exact ⟨hs,run_reduced q t w ht hw,hm⟩
    · contradiction
  · contradiction

#print axioms computable_solve
#print axioms solve_sound
#print axioms checked_erase
#print axioms checked_isSome
#print axioms checked_spec

end XG.LiftRun
