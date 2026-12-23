import EraseSearch
import EraseRecursive

/-! Terminating search with executable success test. The hypothesis on
termination is in Prop and is supplied inside the library. -/
namespace XG.Marked
open XG.LiftRun (Raw)
open XG.Wire (Word)

variable (stopProof : ∀ a, check a = true → Has a)

def extract (a : Raw) : Option Word :=
  if h : check a = true then some (seek a (stopProof a h)) else none

def index (a : Raw) : ℕ := if h : check a = true then first a (stopProof a h) else 0
def stop (a : Raw) (d : ℕ) : Bool := bif check a then (stage a d).isSome else true

theorem indexC : Computable (index stopProof) := by
  have stopC : Computable₂ stop := by
    refine Computable.cond (checkC.comp .fst) ?_ (.const true)
    exact Primrec.option_isSome.to_comp.comp stageP.to_comp
  apply (Partrec.rfind (p := fun a d => Part.some (stop a d)) stopC).of_eq_tot
  intro r
  apply (Nat.mem_rfind (p := fun d => Part.some (stop r d))).mpr
  by_cases h : check r = true
  · rw [index,dite_eq_left h]
    constructor
    · simp [stop,h,at_first]
    · intro m hm
      simp [stop,h,before _ _ hm]
  · simp [index,h,stop]

theorem extractC : Computable (extract stopProof) := by
  refine (Computable.cond checkC (stageP.to_comp.comp Computable.id (indexC stopProof))
    (Computable.const none)).of_eq ?_
  intro r
  by_cases h : check r = true
  · simp [h,extract,index,seek_eq]
  · simp [h,extract]

theorem accepted (a : Raw) : (extract stopProof a).isSome = check a := by
  unfold extract
  split
  · exact ‹check a = true›.symm
  · simp_all

end XG.Marked
