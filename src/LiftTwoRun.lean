import LiftTwo

/-! The exact depth-two decision uses only the signed input word and
the table. After the decision, the erased witness of convergence is
supplied to the length-minimizing lift search. -/
namespace XG.LiftRun
open Wire (erase Word)
variable {k m n : ℕ}

def toLat (a : Raw) : Lat.Query.Data :=
  ((a.1,a.2.1,a.2.2.1,2,a.2.2.2.2.1,
     (List.range a.2.1).map fun _ => 0),source a)

theorem toLat_pack (q : Table k m n) (w : Letters m) :
    toLat (pack q 2 w) = Lat.Query.input q w := by
  simp [toLat,source,pack,Lat.Query.input,Cyclic.Code.pack]

def acceptsTwo (a : Raw) : Bool :=
  if OK a ∧ target a = 2 then (Lat.Query.query (toLat a)).1.isSome else false

theorem acceptsTwo_pack (q : Table k m n) (w : Letters m) :
    acceptsTwo (pack q 2 w) = true ↔ ∃ v, Solves q 2 w v := by
  rw [acceptsTwo,ite_eq_left ⟨pack_ok q 2 w le_rfl,rfl⟩,toLat_pack,two_criterion]

theorem acceptsTwo_iff (a : Raw) :
    acceptsTwo a = true ↔ target a = 2 ∧ Has a := by
  by_cases h : OK a ∧ target a = 2
  · obtain ⟨hok,he⟩ := h
    have H := (congrArg (fun t => pack (Wire.table (data a) hok.2.1) t (typed a hok.2.2)) he.symm).trans
      (pack_table a hok)
    rw [and_iff_right he,← H,acceptsTwo_pack,has_pack _ 2 _ le_rfl]
  · have hn : ¬ (target a = 2 ∧ Has a) := fun e => h ⟨((has_iff a).mp e.2).1,e.1⟩
    simp [acceptsTwo,h,hn]

namespace Allowed
variable (p : Raw → Bool) (hp : ∀ a, p a = true → Has a)

def extract (a : Raw) : Option Word := if h : p a = true then some (seek a (hp a h)) else none

def index (a : Raw) : ℕ := if h : p a = true then first a (hp a h) else 0

def stop (a : Raw) (d : ℕ) : Bool := bif p a then (stage a d).isSome else true

theorem indexC (hc : Computable p) : Computable (index p hp) := by
  have stopC : Computable₂ (stop p) := by
    refine Computable.cond (hc.comp .fst) ?_ (.const true)
    exact Primrec.option_isSome.to_comp.comp primrec_stage.to_comp
  apply (Partrec.rfind (p := fun a d => Part.some (stop p a d)) stopC).of_eq_tot
  intro r
  apply (Nat.mem_rfind (p := fun d => Part.some (stop p r d))).mpr
  by_cases h : p r = true
  · rw [index,dite_eq_left h]
    constructor
    · simp [stop,h,at_first]
    · intro m hm
      simp [stop,h,before _ _ hm]
  · simp [index,h,stop]

theorem computable (hc : Computable p) : Computable (extract p hp) := by
  refine (Computable.cond hc (primrec_stage.to_comp.comp Computable.id (indexC p hp hc))
    (Computable.const none)).of_eq ?_
  intro r
  by_cases h : p r = true
  · simp [h,extract,index,seek_eq]
  · simp [h,extract]

theorem extract_iff (a : Raw) (v : Word) :
    extract p hp a = some v ↔ p a = true ∧ search a = Part.some v := by
  by_cases h : p a = true
  · simp [extract,h,search_eq a (hp a h)]
  · simp [extract,h]

end Allowed

def solveTwo := Allowed.extract acceptsTwo fun a h => ((acceptsTwo_iff a).mp h).2
def codeTwo := viaCode solveTwo

open Primrec in
theorem acceptsTwoC : Computable acceptsTwo := by
  have h : Primrec toLat := by
    unfold toLat
    exact (fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair
      ((const 2).pair ((fst.comp (snd.comp (snd.comp (snd.comp snd)))).pair
        (list_map (list_range.comp (fst.comp snd)) (const 0).to₂)))))).pair PR.sourceP
  have hP : PrimrecPred fun a => OK a ∧ target a = 2 :=
    .and PR.okP (Primrec.eq.comp PR.targetP (const 2))
  refine (Computable.cond hP.decide.to_comp
    (option_isSome.to_comp.comp (Computable.fst.comp (Lat.Query.query_computable.comp h.to_comp)))
    (.const false)).of_eq ?_
  intro a
  by_cases hh : OK a ∧ target a = 2 <;> simp [acceptsTwo,hh]

theorem solveTwoC : Computable solveTwo :=
  Allowed.computable acceptsTwo _ acceptsTwoC

theorem codeTwoC : Computable codeTwo := viaCode_computable solveTwoC

#print axioms codeTwoC
end XG.LiftRun
