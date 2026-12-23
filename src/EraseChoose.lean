import EraseNetwork

/-! Effective minimization of a simultaneous relation in its own alphabet.
A target different from two is an ill-formed exponent query. -/
namespace XG.Marked.Rep
open XG.LiftRun (Raw target source alphabet)
open XG.Wire (Word)
open Primrec

def enabled (a : Raw) : Bool := decide (target a = 2) && check a
def stage (a : Raw) (d : ℕ) : Option Word :=
  Filter.find a [] (fun v => decide (IsRepresentative a v)) d

theorem stage_eq (a : Raw) (d : ℕ) : stage a d =
    (Size.Enum.rows (alphabet a.2.1) d).find? fun v => decide (IsRepresentative a v) := by
  apply Filter.find_eq
  intro v hv i hi
  have H : IsRepresentative a v := of_decide_eq_true hv
  exact Filter.cancel a i v H.2 hi

def ready (a : Raw) (d : ℕ) := bif enabled a then (stage a d).isSome else true

theorem predicateP : PrimrecRel IsRepresentative := by
  have inv : Primrec (@FreeGroup.invRev ℕ) :=
    list_reverse.comp (list_map Primrec.id ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd))).to₂)
  change PrimrecPred (fun z : Raw × Word => IsRepresentative z.1 z.2)
  exact .and (LiftRun.PR.legalP.comp fst snd)
    (matchesP.comp fst (list_append.comp (LiftRun.PR.sourceP.comp fst) (inv.comp snd)))

theorem stageP : Primrec₂ stage := by
  unfold Primrec₂
  simp only [stage_eq]
  exact Size.Enum.findP
    (Size.Enum.rowsP.comp (LiftRun.PR.alphabetP.comp (fst.comp (snd.comp fst))) snd)
    (predicateP.decide.comp (fst.comp fst) snd).to₂

theorem enabledC : Computable enabled := by
  unfold enabled
  exact Primrec.and.to_comp.comp (Primrec.eq.comp LiftRun.PR.targetP (const 2)).decide.to_comp checkC

theorem readyC : Computable₂ ready := by
  refine Computable.cond (enabledC.comp .fst) ?_ (.const true)
  exact Primrec.option_isSome.to_comp.comp stageP.to_comp

variable (a : Raw)

theorem found {d : ℕ} {u : Word} (h : stage a d = some u) :
    u.length = d ∧ IsRepresentative a u := by
  rw [stage_eq] at h
  have hf := List.find?_some h
  exact ⟨(Size.Enum.rows_shape (List.mem_of_find?_eq_some h)).1,
    of_decide_eq_true hf⟩

theorem enough {v : Word} (hv : IsRepresentative a v) :
    (stage a v.length).isSome = true := by
  have hm := Size.Enum.rows_mem v.get fun i =>
    LiftRun.alphabet_mem (v.get i) (hv.1 _ (List.get_mem _ _))
  rw [List.ofFn_get] at hm
  rw [stage_eq,List.find?_isSome]
  exact ⟨v,hm,decide_eq_true hv⟩

theorem termination : ∃ d, ready a d = true := by
  by_cases h : enabled a = true
  · have ⟨ht,hc⟩ := Bool.and_eq_true_iff.mp h
    have hv : Valid a := by
      by_contra hn
      simp [check,hn] at hc
    obtain ⟨k,m,n,b,d,v,_,rfl⟩ := (valid_iff a).mp hv
    have h2 : d = 2 := of_decide_eq_true ht
    subst d
    obtain ⟨u,hu⟩ := (check_two b v).mp hc
    exact ⟨u.length,by simp [ready,h,enough _ hu]⟩
  · exact ⟨0,by simp [ready,h]⟩

def first : ℕ := Nat.find (termination a)
def solve : Option Word := bif enabled a then stage a (first a) else none
def code := LiftRun.viaCode solve

theorem firstC : Computable first := by
  apply (Partrec.rfind (p := fun r d => Part.some (ready r d)) readyC).of_eq_tot
  intro r
  apply (Nat.mem_rfind (p := fun d => Part.some (ready r d))).mpr
  constructor
  · have H : ready r (first r) = true := Nat.find_spec (termination r)
    simp [H]
  · intro j h
    have H : ready r j = false :=
      Bool.eq_false_iff.mpr (fun e => (Nat.not_le_of_lt h) (Nat.find_min' (termination r) e))
    simp [H]

theorem solveC : Computable solve :=
  Computable.cond enabledC (stageP.to_comp.comp Computable.id firstC) (.const none)

theorem codeC : Computable code := LiftRun.viaCode_computable solveC

theorem code_eq : code (Encodable.encode a) = solve a := by
  rw [code,LiftRun.viaCode,(LiftRun.canonical_iff _ a).mpr rfl]

theorem accepted : (solve a).isSome = enabled a := by
  have H : ready a (first a) = true := Nat.find_spec (termination a)
  cases h : enabled a <;> simp_all [ready,solve]

theorem optimum {u : Word} (h : solve a = some u) :
    IsRepresentative a u ∧ ∀ v, IsRepresentative a v → u.length ≤ v.length := by
  have he : enabled a = true := (accepted a).symm.trans (by simp [h])
  simp only [solve,he,Bool.cond_true] at h
  obtain ⟨hl,hu⟩ := found a h
  refine ⟨hu,fun v hv => ?_⟩
  rw [hl]
  exact Nat.find_min' (termination a) (by simp [ready,he,enough _ hv])
end XG.Marked.Rep
