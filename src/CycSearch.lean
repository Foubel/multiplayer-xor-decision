import CycSearchReport
import CycSearchQuery
import CycDilation
import CycPvmPerfect

/-! Uniform executable interface, with exact finite projector and
Born probability data for every returned model. -/
namespace XG.Cyclic.Code

/-- Reconstruct the factor strategy from the very same returned tables.
Every entry is given by integer data, evaluated at a root of unity with
the specified normalization. The last condition applies to every law
on the clauses, including laws with vanishing weights. -/
theorem extract_realizes {a : Raw} {w : Model} (hw : extract a = some w) :
    ∃ h : OK a, letI : NeZero (modulus a) := nz a h
      Positive a w ∧ 0 < mass a w ∧ 0 < denominator a w ∧ w.1 ≤ cap a ∧
      (∀ d, Witness (table a h) (target a) d → w.1 ≤ d) ∧
      ∃ M : Factor.Strategy a.1 a.2.2.1 (modulus a) (fun _ => w.1),
        (∀ x, M.ξ x = Phase.eval (amplitude a w x) / (Real.sqrt (mass a w : ℝ) : ℂ)) ∧
        (∀ i x u b c, (M.measure i x).P u b c =
          Phase.eval (projectEntry a w i x u b c) / (modulus a : ℂ)) ∧
        (∀ i x, (∑ u, root u • (M.measure i x).P u) = Realize.transfer a w i x) ∧
        (∀ j u, Phase.eval (numerator a w j u) / (denominator a w : ℂ) =
          (M.probability (table a h) j u : ℂ)) ∧
        (∀ j, M.clause (table a h) (target a) j = 1) ∧
        (∀ p, (∑ j, p j) = 1 → M.win (table a h) (target a) p = 1) := by
  obtain ⟨h,hb,hp⟩ := extract_sound hw
  let : NeZero (modulus a) := nz a h
  refine ⟨h,hp,Realize.mass_pos a w h hp,Realize.denominator_pos a w h hp,hb,
    fun _ => extract_minimal hw h,Realize.strategy a w h hp,?_,Realize.projector_apply a w hp,
    Realize.spectral a w h hp,Realize.probability_eq a w h hp,
    Realize.perfect a w h hp,Realize.win a w h hp⟩
  intro x
  rw [Realize.amplitude_eq]
  exact Realize.state_apply a w x

universe u
variable {k m n r : ℕ} [NeZero r] (q : Table k m n) (t : Targets m r)
  (hr : 2 ≤ r) (p : Fin m → ℝ) (hp : Law p)

include hp in
theorem value_valid : POVM.commutingValue.{u} q t p = 1 ↔ Valid q t := by
  rw [POVM.value_eq.{u,u}]
  refine ⟨value_to_valid q t p hp,fun h => tensor_to_value q t p hp ?_⟩
  obtain ⟨d,_,hd⟩ := (bounded_witness q t).mp h
  exact ⟨d,witness_tensor q t hd⟩

include hr hp

/-- Every successful natural-number extraction gives one perfect strategy
whose probabilities, for all clauses and answers, are the returned lists
interpreted at the standard root of unity. -/
theorem extract_factors :
    POVM.commutingValue.{u} q t p = 1 ↔
      ∃ w, extractCode (encodeGame q t) = some w ∧ Positive (pack q t) w ∧
        w.1 ≤ dim k m r ∧ Witness q t w.1 ∧ (∀ d, Witness q t d → w.1 ≤ d) ∧
        ∃ M : Factor.Strategy k n r (fun _ => w.1),
          (∀ j, M.clause q t j = 1) ∧
          ∀ j : Fin m, ∀ v : Fin k → ZMod r, ∃ z : BornData,
            born (pack q t) w j (encodeAnswers v) = some z ∧
            z.1.length = r ∧ 0 < z.2 ∧ evalBorn r z = (M.probability q j v : ℂ) := by
  rw [value_valid.{u} q t p hp,extractCode_eq]
  constructor
  · intro hv
    obtain ⟨w,hw,hpos,hu,hd,hmin,_⟩ :=
      (extract_spec q t hr).mp ((code_valid q t hr).mpr hv)
    let h := pack_ok q t hr
    let : NeZero (modulus (pack q t)) := nz _ h
    refine ⟨w,hw,hpos,hu,hd,hmin,Realize.strategy _ w h hpos,?_,?_⟩
    · intro j
      have he := Realize.perfect _ w h hpos j
      rw [table_pack,target_pack] at he
      exact he
    · intro j v
      refine ⟨_,born_eq _ w h hpos j v,Phase.coeffs_length _,
        Realize.denominator_pos _ w h hpos,?_⟩
      have he := Realize.probability_eq _ w h hpos j v
      rw [table_pack] at he
      exact (evalBorn_coeffs (numerator (pack q t) w j v) _).trans he
  · rintro ⟨w,_,_,_,hd,_⟩
    exact witness_valid q t hd

/-- Below one, the negative branch exhibits a shortest signed word.
The converse uses strict positivity of all clause weights. -/
theorem refutation_factors :
    POVM.commutingValue.{u} q t p < 1 ↔ ∃ l : List (Fin m × Bool),
      refutation (pack q t) = some (l.map Wire.erase) ∧
      exactWord q (FreeGroup.mk l) ∧ score t (FreeGroup.mk l) ≠ 1 ∧
      ∀ v : List (Fin m × Bool), exactWord q (FreeGroup.mk v) →
        score t (FreeGroup.mk v) ≠ 1 → l.length ≤ v.length := by
  rw [← signed_spec q t hr,← value_valid.{u} q t p hp]
  refine ⟨ne_of_lt,fun h => lt_of_le_of_ne ?_ h⟩
  rw [POVM.value_eq.{u,u}]
  exact Real.sSup_le (upper q t p hp) zero_le_one

#print axioms extract_realizes
#print axioms extract_factors
#print axioms refutation_factors
#print axioms Realize.probability_bounds
#print axioms Realize.probability_losing
#print axioms Realize.probability_total
#print axioms Realize.probability_perfect

end XG.Cyclic.Code
