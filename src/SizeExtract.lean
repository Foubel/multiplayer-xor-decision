import SizeExtractBorn
import SizeExtractNegative

/-!
Two-sided certificate output with no evaluation of the dimension bound.
On positive instances the lists determine the state and the projectors
coefficient by coefficient, including the rational Born distribution.
-/

namespace XG.Size
open Wire

/-- One search for both outputs. A pair of missing certificates denotes
a malformed input. -/
def report (r : Raw) : Option Model × Option Word :=
  if h : OK r then
    let d := Check.first r h
    match Check.reject r d with
    | some l => (none,some l)
    | none => (Visit.atSize r d,none)
  else (none,none)

theorem report_eq (r : Raw) : report r = (extract r,refutation r) := by
  by_cases h : OK r
  · simp only [report,extract,refutation,dite_eq_left h]
    cases Check.reject r (Check.first r h) <;> rfl
  · simp [report,extract,refutation,h]

theorem computable_report : Computable report :=
  (primrec_extract.to_comp.pair computable_refutation).of_eq (fun r => (report_eq r).symm)

theorem extract_typed {r : Raw} {w : Model} (hw : extract r = some w) :
    ∃ (h : OK r) (d : ℕ) (hd : 0 < d) (f : Switch r.1 r.2.2.1 d) (g : Mark r.1 d),
      w = (d,display f,view hd g) ∧ d ≤ dim r.1 r.2.1 ∧ Invol f ∧
      Marked (table r h) (target r) f g ∧
      ∀ e, Witness (table r h) (target r) e → d ≤ e := by
  rw [extract_eq] at hw
  exact produce_typed hw

/-- The measured observable is exactly the permutation matrix of the switch. -/
theorem Realize.difference (r : Raw) (w : Model) (h : OK r) (hp : Positive r w)
    (i : Fin r.1) (x : Fin r.2.2.1) :
    ((Realize.strategy r w h hp).measure i x).P false -
      ((Realize.strategy r w h hp).measure i x).P true = Realize.transfer r w i x := by
  let A := Realize.transfer r w i x
  change (2 : ℂ)⁻¹ • (1 + A) - (2 : ℂ)⁻¹ • (1 - A) = A
  rw [← smul_sub,show 1 + A - (1 - A) = A + A by abel,← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem extract_realizes {r : Raw} {w : Model} (hw : extract r = some w) :
    ∃ (h : OK r) (hp : Positive r w), 0 < mass r w ∧
      (∀ d, Witness (table r h) (target r) d → w.1 ≤ d) ∧
      (∀ i x, Function.Involutive (Realize.permutation r w hp i x)) ∧
      ∃ M : Binary.Factor.Strategy r.1 r.2.2.1 (fun _ => w.1),
        (∀ a, M.ξ a = (amplitude w (vec a) : ℂ) / (Real.sqrt (mass r w : ℝ) : ℂ)) ∧
        (∀ i x u a b, (M.measure i x).P u a b = (projectEntry w i x u a b : ℂ) / 2) ∧
        (∀ i x a b, ((M.measure i x).P false - (M.measure i x).P true) a b =
          if Realize.permutation r w hp i x a = b then 1 else 0) ∧
        (∀ j u, (probability r w j u : ℝ) = M.probability (table r h) j u) ∧
        (∀ j, M.clause (table r h) (target r) j = 1) ∧
        (∀ p, (∑ j, p j) = 1 → M.win (table r h) (target r) p = 1) := by
  obtain ⟨h,_,hp⟩ := extract_sound hw
  refine ⟨h,hp,Realize.mass_pos r w h hp,fun _ => extract_minimal hw h,
    Realize.permutation_invol r w hp,Realize.strategy r w h hp,Realize.state_apply r w,
    Realize.projector_apply r w,?_,Realize.probability_eq r w h hp,
    Realize.perfect r w h hp,Realize.win r w h hp⟩
  intro i x a b
  rw [Realize.difference,Realize.transfer_apply r w hp]

theorem report_spec (r : Raw) :
    (¬OK r ∧ report r = (none,none)) ∨
    (OK r ∧ decideRaw r = true ∧ ∃ w, report r = (some w,none) ∧ Positive r w) ∨
    (OK r ∧ decideRaw r = false ∧ ∃ l, report r = (none,some l) ∧ Negative r l ∧
      ∀ v, Negative r v → l.length ≤ v.length) := by
  by_cases h : OK r
  · rw [report_eq]
    cases hd : decideRaw r with
    | true =>
      have hw : (extract r).isSome = true := (extract_isSome r).trans hd
      obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hw
      have hl : refutation r = none := by
        cases hl : refutation r with
        | none => rfl
        | some l =>
          have hg := ((refutation_iff r).mp (Option.isSome_iff_exists.mpr ⟨l,hl⟩)).2
          simp [hd] at hg
      exact .inr (.inl ⟨h,rfl,w,by rw [hw,hl],(extract_sound hw).2.2⟩)
    | false =>
      obtain ⟨l,hl,hn,hmin⟩ := (negative_spec r).mp ⟨h,hd⟩
      have hw : extract r = none := by
        have hg := (extract_isSome r).trans hd
        simpa using hg
      exact .inr (.inr ⟨h,rfl,l,by rw [hw,hl],hn,hmin⟩)
  · exact .inl ⟨h,by simp [report,h]⟩

universe u

theorem extract_factors {k m n : ℕ} (q : Table k m n) (t : Targets m)
    (p : Fin m → ℝ) (hp : Law p) :
    Binary.Large.Effect.commutingValue.{u} q t p = 1 ↔
    ∃ w, extract (pack q t) = some w ∧ Positive (pack q t) w ∧
      w.1 ≤ dim k m ∧ Witness q t w.1 ∧
      (∀ d, Witness q t d → w.1 ≤ d) ∧
      (0 < w.1 ∧ ∃ M : Binary.Factor.Strategy k n (fun _ => w.1),
        ∀ j, M.clause q t j = 1) := by
  rw [extract_eq]
  exact construct_factors q t p hp

#print axioms extract_eq
#print axioms primrec_extract
#print axioms extract_realizes
#print axioms extract_factors
#print axioms negative_spec
#print axioms computable_report
#print axioms report_spec
end XG.Size

