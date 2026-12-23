import ObsProj
import ObsBorn
import ObsScore

/-! The numerical score in equation (2.7), including the exact set of
attainable scores. -/
namespace XG.Ref
noncomputable section
universe u

variable {k m n : ℕ} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (q : Table k m n) (t : Targets m) (hm : 0 < m)

def uniform (m : ℕ) (_ : Fin m) : ℝ := (m : ℝ)⁻¹

include hm in
theorem uniform_law : Law (uniform m) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  exact ⟨fun _ => inv_pos.mpr hm',by simp [uniform,hm'.ne']⟩

include hm in
theorem score_eq [CompleteSpace V] (M : Obs k n V) (P : Binary.Large.Model k n V)
    (hp : P.Projective) (hξ : P.ξ = M.ψ)
    (hX : ∀ i x, P.P i x false - P.P i x true = M.X i x) :
    M.score q t = (Binary.Large.Model.score P.projectiveProb q t (uniform m) : ℂ) := by
  rw [M.score_average q t hm, Binary.Large.Model.score, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [born M P hp hξ hX q t e, Complex.ofReal_mul, uniform, Complex.ofReal_inv,
    Complex.ofReal_natCast]

include hm in
theorem real_score [CompleteSpace V] (M : Obs k n V) :
    (M.score q t).im = 0 ∧ 0 ≤ (M.score q t).re ∧ (M.score q t).re ≤ 1 := by
  obtain ⟨P,hP,hξ,hX⟩ := M.to_projectors
  have h : Binary.Large.Model.score P.projectiveProb q t (uniform m) ∈
      Binary.Large.outcomes.{u} q t (uniform m) :=
    ⟨V,inferInstance,inferInstance,inferInstance,P,hP,rfl⟩
  rw [Binary.Large.outcomes_eq] at h
  rw [score_eq q t hm M P hP hξ hX, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl,Binary.outcomes_range q t _ (uniform_law hm) h⟩

include hm in
theorem scores_eq :
    scores.{u} q t = Binary.Large.outcomes.{u} q t (uniform m) := by
  ext z
  constructor
  · rintro ⟨V,g,I,c,M,hM⟩
    obtain ⟨P,hP,hξ,hX⟩ := M.to_projectors
    exact ⟨V,g,I,c,P,hP,Complex.ofReal_inj.mp ((score_eq q t hm M P hP hξ hX).symm.trans hM)⟩
  · rintro ⟨V,g,I,c,P,hP,rfl⟩
    obtain ⟨M,hξ,hX⟩ := from_projectors P hP
    exact ⟨V,g,I,c,M,score_eq q t hm M P hP hξ hX⟩

include hm in
theorem attained : 1 ∈ scores.{u} q t ↔ perfect.{u} q t := by
  constructor
  · rintro ⟨V,g,I,c,M,hM⟩
    rw [Complex.ofReal_one] at hM
    exact ⟨V,g,I,c,M,(M.eq_one_iff q t hm).mp hM⟩
  · rintro ⟨V,g,I,c,M,hM⟩
    exact ⟨V,g,I,c,M,((M.eq_one_iff q t hm).mpr hM).trans Complex.ofReal_one.symm⟩

include hm in
theorem threshold :
    (sSup (scores.{u} q t) = 1 ↔ perfect.{u} q t) ∧
    (perfect.{u} q t ↔ Binary.Factor.Perfect q t) := by
  rw [← attained.{u} q t hm, scores_eq q t hm]
  obtain ⟨_,a,b,c,d⟩ := Binary.Large.certificate.{u} q t _ (uniform_law hm)
  exact ⟨a,a.symm.trans (b.trans (c.trans d))⟩

end
end XG.Ref
