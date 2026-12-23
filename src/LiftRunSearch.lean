import LiftRunGuide

/-! Exact-length search. A projected reduced word of length d excludes
candidates shorter than d. The remaining candidates are enumerated
depth first. At equal length the source word has priority. -/
namespace XG.LiftRun
open Wire (Word)
variable (a : Raw)

def alphabet (m : ℕ) : List Fox.Letter :=
  (List.range m).flatMap fun i => [(i,true),(i,false)]

theorem alphabet_mem {m : ℕ} (u : Fox.Letter) (h : u.1 < m) :
    u ∈ alphabet m := by
  refine List.mem_flatMap.mpr ⟨_,List.mem_range.mpr h,?_⟩
  rcases u with ⟨i,b⟩
  cases b <;> simp

def enumerate (d : ℕ) : Option Word :=
  Guide.walk a (alphabet a.2.1) d (Guide.profile a []) []

theorem enumerate_eq (d : ℕ) :
    enumerate a d = (Size.Enum.rows (alphabet a.2.1) d).find? fun v => decide (Good a v) := by
  rw [enumerate,Guide.walk_eq,Size.Visit.rows_eq (alphabet a.2.1) _ (Size.Visit.elems (alphabet a.2.1))
    (fun _ => rfl),← Size.Visit.find_eq]
  simp [Guide.finish]

theorem enumerate_sound {d : ℕ} {v : Word} (hv : enumerate a d = some v) :
    v.length = d ∧ Good a v := by
  rw [enumerate_eq] at hv
  have ht := List.find?_some hv
  exact ⟨(Size.Enum.rows_shape (List.mem_of_find?_eq_some hv)).1,
    of_decide_eq_true ht⟩

theorem enumerate_complete {v : Word} (hv : Good a v) :
    (enumerate a v.length).isSome = true := by
  have hm := Size.Enum.rows_mem v.get fun i => alphabet_mem (v.get i) (hv.1 _ (List.get_mem _ _))
  rw [List.ofFn_get] at hm
  rw [enumerate_eq,List.find?_isSome]
  exact ⟨v,hm,decide_eq_true hv⟩

def Possible (d : ℕ) : Prop :=
  ∀ i < a.1, let n := (FreeGroup.reduce (Wire.read (data a) (source a) i)).length
    n ≤ d ∧ n % 2 = d % 2

instance (d : ℕ) : Decidable (Possible a d) := by unfold Possible; infer_instance

theorem possible {v : Word} (hv : Good a v) : Possible a v.length := by
  intro i hi
  exact Guide.fits a (p := []) (s := v) hv _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

def stage (d : ℕ) : Option Word :=
  if OK a ∧ Possible a d then
    if (source a).length = d ∧ Good a (source a) then some (source a)
    else enumerate a d
  else none

theorem stage_sound {d : ℕ} {v : Word} (h : stage a d = some v) :
    OK a ∧ v.length = d ∧ Good a v := by
  unfold stage at h
  split at h
  · rename_i h₁
    refine ⟨h₁.1,?_⟩
    split at h
    · rwa [← Option.some.inj h]
    · exact enumerate_sound a h
  · contradiction

theorem stage_complete (h : OK a) {v : Word} (hv : Good a v) :
    (stage a v.length).isSome = true := by
  rw [stage,ite_eq_left ⟨h,possible a hv⟩]
  split
  · rfl
  · exact enumerate_complete a hv

theorem stage_iff (d : ℕ) :
    (stage a d).isSome = true ↔ OK a ∧ ∃ v, v.length = d ∧ Good a v := by
  constructor
  · intro hs
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨h,hl,hg⟩ := stage_sound a hv
    exact ⟨h,v,hl,hg⟩
  · rintro ⟨h,v,rfl,hv⟩
    exact stage_complete a h hv

namespace PR
open Primrec

theorem alphabetP : Primrec alphabet := by
  unfold alphabet
  apply list_flatMap list_range
  exact (list_cons.comp (snd.pair (const true))
    (list_cons.comp (snd.pair (const false)) (const []))).to₂

theorem enumerateP : Primrec₂ enumerate := by
  unfold Primrec₂
  simp only [enumerate_eq]
  exact Size.Enum.findP
    (Size.Enum.rowsP.comp (alphabetP.comp (fst.comp (snd.comp fst))) snd)
    (goodP.decide.comp (fst.comp fst) snd).to₂

theorem possibleP : PrimrecRel Possible := by
  change PrimrecPred (fun z : Raw × ℕ => Possible z.1 z.2)
  unfold Possible
  apply Wire.PR.bounded (fst.comp fst)
  have hl := list_length.comp (Wire.PR.reduceP.comp
    (Wire.PR.readP (dataP.comp (fst.comp (fst (α := Raw × ℕ) (β := ℕ))))
      (sourceP.comp (fst.comp fst)) snd))
  exact .and (nat_le.comp hl (snd.comp fst))
    (Primrec.eq.comp (nat_mod.comp hl (const 2)) (nat_mod.comp (snd.comp fst) (const 2)))

end PR

open Primrec in
theorem primrec_stage : Primrec₂ stage := by
  unfold Primrec₂ stage
  exact Primrec.ite (.and (PR.okP.comp fst) (PR.possibleP.comp fst snd))
    (Primrec.ite (.and (Primrec.eq.comp (list_length.comp (PR.sourceP.comp fst)) snd)
      (PR.goodP.comp fst (PR.sourceP.comp fst))) (option_some.comp (PR.sourceP.comp fst))
      (PR.enumerateP.comp fst snd)) (const none)

#print axioms stage_iff
#print axioms primrec_stage
end XG.LiftRun
