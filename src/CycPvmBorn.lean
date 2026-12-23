import CycPvmWeighted

/-! Products of commuting projections form a projective measurement on
tuples of answers. The joint observable is diagonal with eigenvalue labelled
by the sum of those answers. -/
namespace XG.Cyclic.PVM
noncomputable section

variable {k m n d r : ℕ} [NeZero r]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (M : PVM k n r V) (x : Fin k → Fin n)

/-- Induction is performed on a list of players indexed by Fin d. -/
def project (f : Fin d → Fin k) (a : Fin d → ZMod r) : V →L[ℂ] V :=
  ((List.finRange d).map (fun i => M.P (f i) (x (f i)) (a i))).prod

def joint (f : Fin d → Fin k) : V ≃ₗᵢ[ℂ] V :=
  ((List.finRange d).map (fun i => M.toPlay.U (f i) (x (f i)))).prod

private def answers (d r : ℕ) : ZMod r × (Fin d → ZMod r) ≃ (Fin (d+1) → ZMod r) :=
  Fin.consEquiv (fun _ => ZMod r)

omit [NeZero r] in
private theorem sum_answers (b : ZMod r) (a : Fin d → ZMod r) :
    (∑ i, answers d r (b,a) i) = b + ∑ i, a i := by
  rw [Fin.sum_univ_succ]
  simp [answers,Fin.consEquiv_apply]

private theorem project_cons (f : Fin (d+1) → Fin k) (z : ZMod r × (Fin d → ZMod r)) :
    M.project x f (answers d r z) =
      jointPair (M.P (f 0) (x (f 0))) (M.project x (f ∘ Fin.succ)) z := by
  unfold project jointPair
  rw [List.finRange_succ]
  simp [answers,Fin.consEquiv_apply,Function.comp_def]

private theorem joint_cons (f : Fin (d+1) → Fin k) :
    M.joint x f = M.toPlay.U (f 0) (x (f 0)) * M.joint x (f ∘ Fin.succ) := by
  unfold joint
  rw [List.finRange_succ]
  simp [Function.comp_def]

theorem project_pvm (f : Fin d → Fin k) (h : Function.Injective f) :
    Projections (M.project x f) := by
  induction d with
  | zero =>
    have e : ∀ a : Fin 0 → ZMod r, M.project x f a = 1 := fun _ => by simp [project]
    refine ⟨?_,?_,?_⟩
    · simp [e]
    · intro a b
      simp [e,Subsingleton.elim a b]
    · simp [e]
  | succ d ih =>
    have hc (z : ZMod r) (a : Fin d → ZMod r) :
        Commute (M.P (f 0) (x (f 0)) z) (M.project x (f ∘ Fin.succ) a) := by
      apply Commute.list_prod_right
      intro A hA
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hA
      exact M.cross _ _ (fun he => Fin.succ_ne_zero i (h he).symm) _ _ _ _
    have ht := ih (f ∘ Fin.succ) (h.comp (Fin.succ_injective d))
    exact ((M.pvm _ _).jointPair_of_commute ht hc).reindex (answers d r) (M.project_cons x f)

theorem joint_weighted (f : Fin d → Fin k) :
    asOp (M.joint x f) = weighted (M.project x f) (fun a => root (∑ i, a i)) := by
  induction d with
  | zero => simp [joint,weighted,project]
  | succ d ih =>
    rw [M.joint_cons,map_mul,M.asOp_U,ih,weighted_jointPair]
    unfold weighted
    rw [← (answers d r).sum_comp]
    apply Finset.sum_congr rfl
    rintro ⟨b,a⟩ _
    simp only [sum_answers,root_add,M.project_cons]

variable (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

/-- The Born probability of a full tuple of answers to one clause. -/
def probability (e : Fin m) (a : Fin k → ZMod r) : ℝ :=
  ‖M.project (fun i => q i e) id a M.ξ‖^2

theorem probability_nonneg (e : Fin m) (a : Fin k → ZMod r) : 0 ≤ M.probability q e a :=
  sq_nonneg _

theorem probability_total (e : Fin m) : ∑ a, M.probability q e a = 1 := by
  unfold probability
  rw [(M.project_pvm _ id Function.injective_id).total_mass,M.unit,one_pow]

def clause (e : Fin m) : ℝ :=
  ∑ a : Fin k → ZMod r, if (∑ i, a i) = t e then M.probability q e a else 0

def win : ℝ := ∑ e, p e * M.clause q t e

def fail (e : Fin m) : ℝ :=
  losingMass (M.project (fun i => q i e) id) (fun a => ∑ i, a i) (t e) M.ξ

theorem fail_nonneg (e : Fin m) : 0 ≤ M.fail q t e :=
  losingMass_nonneg _ _ _ _

theorem clause_nonneg (e : Fin m) : 0 ≤ M.clause q t e := by
  apply Finset.sum_nonneg
  intro a _
  split
  · exact M.probability_nonneg _ _ _
  · exact le_rfl

theorem clause_add_fail (e : Fin m) : M.clause q t e + M.fail q t e = 1 := by
  rw [← M.probability_total q e,clause,fail,losingMass,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∑ i, a i = t e <;> simp [h,probability]

theorem error_bound (e : Fin m) : M.toPlay.err q t e ^ 2 ≤ 4 * M.fail q t e := by
  let x := fun i => q i e
  have H := (M.project_pvm x id Function.injective_id).sq_error
    (fun a => ∑ i, a i) (t e) M.ξ
  rw [← M.joint_weighted x id,asOp_apply] at H
  exact H

theorem fail_zero_iff (e : Fin m) :
    M.fail q t e = 0 ↔
      ∀ a : Fin k → ZMod r, ∑ i, a i ≠ t e → M.project (fun i => q i e) id a M.ξ = 0 := by
  let P := M.project (fun i => q i e) id
  have H (a : Fin k → ZMod r) (_ : a ∈ Finset.univ) :
      0 ≤ if (∑ i, a i) = t e then 0 else ‖P a M.ξ‖ ^ 2 := by
    split
    · exact le_rfl
    · exact sq_nonneg _
  rw [fail,losingMass,Finset.sum_eq_zero_iff_of_nonneg H]
  simp [P]

theorem clause_iff (e : Fin m) : M.clause q t e = 1 ↔ M.fail q t e = 0 := by
  have H := M.clause_add_fail q t e
  exact ⟨fun h => add_left_cancel ((H.trans h.symm).trans (add_zero _).symm),
    fun h => by rwa [h,add_zero] at H⟩

theorem perfect_iff (e : Fin m) : M.clause q t e = 1 ↔
    M.toPlay.joint q e M.ξ = root (t e) • M.ξ := by
  rw [M.clause_iff,M.fail_zero_iff]
  let x := fun i => q i e
  have H := (M.project_pvm x id Function.injective_id).eigen_iff
    (fun a => root (∑ i, a i)) (root (t e)) M.ξ
  rw [← M.joint_weighted x id,asOp_apply] at H
  simp only [root_injective.ne_iff] at H
  exact H.symm

theorem loss_total (hp : Law p) : ∑ e, p e * M.fail q t e = 1 - M.win q t p := by
  rw [eq_sub_iff_add_eq,win,← Finset.sum_add_distrib,← hp.2]
  apply Finset.sum_congr rfl
  intro e _
  rw [add_comm,← mul_add,M.clause_add_fail,mul_one]

theorem win_le (hp : Law p) : M.win q t p ≤ 1 := by
  rw [← sub_nonneg,← M.loss_total q t p hp]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hp.1 _).le (M.fail_nonneg _ _ _)

theorem win_iff (hp : Law p) : M.win q t p = 1 ↔ ∀ e, M.clause q t e = 1 := by
  have h (e : Fin m) (_ : e ∈ Finset.univ) : 0 ≤ p e * M.fail q t e :=
    mul_nonneg (hp.1 _).le (M.fail_nonneg _ _ _)
  rw [eq_comm,← sub_eq_zero,← M.loss_total q t p hp,Finset.sum_eq_zero_iff_of_nonneg h]
  simp only [Finset.mem_univ,forall_const,mul_eq_zero,(hp.1 _).ne',false_or,M.clause_iff]

#print axioms probability_total
#print axioms error_bound
#print axioms perfect_iff
#print axioms win_iff
end
end XG.Cyclic.PVM
