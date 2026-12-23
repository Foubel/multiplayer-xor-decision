import LiftRunSearch

/-! The partial map and its executable realization with an erased proof
of convergence. The domain need not be restricted to the promise. -/
namespace XG.LiftRun
open Wire (Word)
variable (a : Raw)

def search : Part Word := Nat.rfindOpt (stage a)

theorem partrec_search : Partrec search := Partrec.rfindOpt primrec_stage.to_comp

def Has : Prop := ∃ d, (stage a d).isSome = true

theorem has_iff : Has a ↔ OK a ∧ ∃ v, Good a v := by
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨h,v,_,hv⟩ := (stage_iff a d).mp hd
    exact ⟨h,v,hv⟩
  · rintro ⟨h,v,hv⟩
    exact ⟨_,stage_complete a h hv⟩

theorem search_dom : (search a).Dom ↔ OK a ∧ ∃ v, Good a v := by
  rw [← has_iff,search,Nat.rfindOpt_dom,Has]
  simp only [Option.isSome_iff_exists,Option.mem_def]

variable (h : Has a)

def first : ℕ := Nat.find h

theorem at_first : (stage a (first a h)).isSome = true := Nat.find_spec h

theorem before {d : ℕ} (hd : d < first a h) : (stage a d).isSome = false :=
  Bool.eq_false_iff.mpr (fun e => (Nat.not_le_of_lt hd) (Nat.find_min' h e))

def seek : Word := (stage a (first a h)).get (at_first a h)

theorem seek_eq : stage a (first a h) = some (seek a h) :=
  (Option.some_get (at_first a h)).symm

theorem seek_spec : OK a ∧ Good a (seek a h) ∧
    ∀ v, Good a v → (seek a h).length ≤ v.length := by
  obtain ⟨ha,hl,hg⟩ := stage_sound a (seek_eq a h)
  refine ⟨ha,hg,fun v hv => ?_⟩
  rw [hl]
  exact Nat.find_min' h (stage_complete a ha hv)

theorem search_eq : search a = Part.some (seek a h) := by
  apply Part.eq_some_iff.mpr
  unfold search Nat.rfindOpt
  refine Part.mem_bind_iff.mpr ⟨first a h,Nat.mem_rfind.mpr ⟨?_,?_⟩,
    Part.mem_coe.mpr (seek_eq a h)⟩
  · simp [at_first]
  · intro j hj
    simp [before a h hj]

#print axioms partrec_search
#print axioms search_dom
#print axioms seek_spec
#print axioms search_eq

end XG.LiftRun
