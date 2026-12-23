import XorMain
import PvmGap

/-!
Énoncés fermés avec la loi de Born. Chaque issue est une fonction de
tous les joueurs vers Bool. Une stratégie commutante porte des projections
orthogonales binaires sur un Hilbert complexe. Les stratégies tensorielles
sont décrites en coordonnées et utilisent une dimension locale finie.
-/
namespace XG.Binary
noncomputable section

variable {k m n : ℕ} (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

theorem PVM.win_iff {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : PVM k n V) (hp : Law p) :
    M.win q t p = 1 ↔ ∀ e, M.clause q t e = 1 := by
  constructor
  · intro h e
    rw [M.win_eq q t p hp, Play.win] at h
    have hl : p e * (M.toPlay.err q t e)^2 / 4 ≤ M.toPlay.loss q t p :=
      Finset.single_le_sum (f := fun a => p a * (M.toPlay.err q t a)^2 / 4)
      (fun a _ => div_nonneg (mul_nonneg (hp.1 _).le (sq_nonneg _)) (by norm_num))
      (Finset.mem_univ e)
    have hz : (M.toPlay.err q t e)^2 = 0 := by
      by_contra hn
      have hh := mul_pos (hp.1 e) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hn))
      linarith
    rw [clause_eq,hz,zero_div,sub_zero]
  · intro h
    simpa [win,h] using hp.2

def tensorOutcomes : Set ℝ :=
  {z | ∃ d : ℕ, 0 < d ∧ ∃ M : PVM k n (Space k d), Local M ∧ M.win q t p = z}

def tensorValue := sSup (tensorOutcomes q t p)

theorem tensor_subset : tensorOutcomes q t p ⊆ outcomes q t p := by
  rintro _ ⟨d,hd,M,hM,rfl⟩
  exact ⟨_,inferInstance,inferInstance,inferInstance,M,rfl⟩

theorem tensor_le (hp : Law p) : tensorValue q t p ≤ commutingValue q t p := by
  refine Real.sSup_le (fun z hz => le_csSup ?_ (tensor_subset q t p hz))
    (value_range q t p hp).1
  exact ⟨1,fun x hx => (outcomes_range q t p hp hx).2⟩

theorem tensor_perfect_iff (hp : Law p) :
    TensorPerfect q t ↔ 1 ∈ tensorOutcomes q t p := by
  constructor
  · rintro ⟨d,hd,M,hM,h⟩
    exact ⟨d,hd,M,hM,(M.win_iff q t p hp).mpr h⟩
  · rintro ⟨d,hd,M,hM,h⟩
    exact ⟨d,hd,M,hM,(M.win_iff q t p hp).mp h⟩

theorem threshold (hp : Law p) :
    commutingValue q t p = 1 ↔ TensorPerfect q t :=
  finite_realization q t p XG.certificate.2.1 hp

theorem decision (hp : Law p) :
    (decideXor q t = true ↔ commutingValue q t p = 1) ∧
    (decideXor q t = true ↔ TensorPerfect q t) :=
  decides q t p decideXor XG.certificate.2.2 hp

theorem tensor_value_one (hp : Law p) :
    tensorValue q t p = 1 ↔ commutingValue q t p = 1 := by
  constructor
  · intro h
    exact le_antisymm (value_range q t p hp).2 (h ▸ tensor_le q t p hp)
  · intro h
    have ht := (tensor_perfect_iff q t p hp).mp ((threshold q t p hp).mp h)
    have b : BddAbove (tensorOutcomes q t p) :=
      ⟨1,fun z hz => (outcomes_range q t p hp (tensor_subset q t p hz)).2⟩
    exact le_antisymm ((tensor_le q t p hp).trans_eq h) (le_csSup b ht)

theorem tensor_nonempty : (tensorOutcomes q t p).Nonempty := by
  let M : Play k n (Space k 1) := {
    v := EuclideanSpace.single (fun _ => 0) 1
    unit := by simp [EuclideanSpace.single]
    U := fun _ _ => 1
    square := fun _ _ => one_mul _
    cross := fun _ _ _ _ _ => Commute.one_left _ }
  have h : XG.Local M := fun i _ => OnCoord.ident i
  exact ⟨_,1,by decide,ofPlay M,local_ofPlay h,rfl⟩

theorem attained_iff (hp : Law p) :
    1 ∈ outcomes q t p ↔ commutingValue q t p = 1 := by
  constructor
  · intro h
    exact le_antisymm (value_range q t p hp).2
      (le_csSup ⟨1,fun x hx => (outcomes_range q t p hp hx).2⟩ h)
  · intro h
    exact tensor_subset q t p ((tensor_perfect_iff q t p hp).mp ((threshold q t p hp).mp h))

theorem valid_iff (hp : Law p) :
    Valid q t ↔ commutingValue q t p = 1 := by
  refine ⟨?_,value_to_valid q t p hp⟩
  intro h
  rw [commutingValue_eq q t p hp]
  exact (exact_threshold q t p hp lifting.localTruncation).1.mpr h

/-- Une réponse négative donne un mot réfutant et un écart strict valable
pour les deux suprema. Le mot dépend des données finies seules. -/
theorem negative_gap (h : decideXor q t = false) :
    ∃ d : ℕ, Search.Refuted q t d ∧ ∀ (p : Fin m → ℝ), Law p →
      ∀ μ : ℝ, 0 < μ → (∀ i, μ ≤ p i) →
        tensorValue q t p ≤ commutingValue q t p ∧
        commutingValue q t p ≤ 1 - μ / (d:ℝ)^2 ∧ 1 - μ / (d:ℝ)^2 < 1 := by
  have hn : ¬ Valid q t := by
    intro hv
    have e : decideXor q t = true := (Search.run_spec q t (lifting.total q t)).2 hv
    rw [h] at e
    contradiction
  obtain ⟨d,hd⟩ := (Search.refuted_iff q t).mpr hn
  refine ⟨d,hd,fun p hp μ hm hμ => ?_⟩
  obtain ⟨hpos,hgap⟩ := refuted_gap q t p hp hd hμ
  exact ⟨tensor_le q t p hp,hgap,sub_lt_self _ (div_pos hm (by positivity))⟩

/-- Chaîne d'équivalences portant uniquement sur la probabilité de gagner. -/
theorem certificate (hp : Law p) :
    (decideXor q t = true ↔ commutingValue q t p = 1) ∧
    (commutingValue q t p = 1 ↔ 1 ∈ outcomes q t p) ∧
    (1 ∈ outcomes q t p ↔ tensorValue q t p = 1) ∧
    (tensorValue q t p = 1 ↔ 1 ∈ tensorOutcomes q t p) ∧
    (1 ∈ tensorOutcomes q t p ↔ TensorPerfect q t) :=
  ⟨(decision q t p hp).1,(attained_iff q t p hp).symm,
    (attained_iff q t p hp).trans (tensor_value_one q t p hp).symm,
    (tensor_value_one q t p hp).trans ((threshold q t p hp).trans (tensor_perfect_iff q t p hp)),
    (tensor_perfect_iff q t p hp).symm⟩

#print axioms XG.Binary.tensor_nonempty
#print axioms XG.Binary.decision
#print axioms XG.Binary.negative_gap
#print axioms XG.Binary.certificate
end
end XG.Binary
