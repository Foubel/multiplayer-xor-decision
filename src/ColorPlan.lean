import ColorForm

/-! Iterating the Fox step to simultaneous integer quotas. -/
namespace XG.Col
noncomputable section
open XG.Aug Form

variable {W I : Type} [Group W] [DecidableEq I] (N : I → Subgroup W) (J : Finset I)
  (a : I → ℕ) (d : ℕ)

structure Plan where
  θ : Finset I → ZR W →ₗ[ℤ] ZR W
  total : ∀ z, ∑ B ∈ J.powerset, θ B z = z
  graded : ∀ B z, θ B z ∈ enough N a B
  kill : ∀ i ∈ J, ∀ B, i ∉ B → ∀ z, (a i = 0 ∨ z ∈ Kpow (N i).subtype d) → θ B z = 0

def basePlan (h : ∀ j ∈ J, a j = 0) : Plan N J a 0 where
  θ B := if B = J then LinearMap.id else 0
  total z := by
    rw [Finset.sum_eq_single_of_mem J (by simp)]
    · simp
    · intro B _ hB; simp [hB]
  graded B z := by
    by_cases he : B = J
    · subst B; simpa using (enough_free (N := N) h z)
    · simp [he]
  kill i hi B hB _ _ := by
    have e : B ≠ J := by rintro rfl; contradiction
    simp [e]

def doneSet := J.filter (fun i => a i = 0)
abbrev Task := {v : Mark N // v.i ∈ J ∧ 0 < a v.i}

def letter (v : Task N J a) : W := v.val.u

theorem credit (v : Task N J a) : ∑ i ∈ J, dec a v.val.i i < ∑ i ∈ J, a i := by
  apply Finset.sum_lt_sum
  · intro j _
    unfold dec; split <;> omega
  · exact ⟨v.val.i,v.property.1,by rw [dec_self]; exact Nat.sub_lt v.property.2 (by decide)⟩

omit [DecidableEq I] in
theorem available (i : I) (hi : i ∈ J) (hp : 0 < a i) :
    N i ≤ resolved (letter N J a) := by
  intro u hu
  exact resolved_v (letter N J a) ⟨⟨i,u,hu⟩,hi,hp⟩

variable (R : ∀ v : Task N J a, Plan N J (dec a v.val.i) d)

def collect (B : Finset I) : Coord (Task N J a) W →ₗ[ℤ] ZR W :=
  Finsupp.lsum ℤ fun v =>
    (LinearMap.mulRight ℤ (diff (letter N J a v))).comp ((R v).θ B)

theorem collect_eval (B : Finset I) (t : Coord (Task N J a) W) :
    collect N J a d R B t =
      ∑ v ∈ t.support, (R v).θ B (t v) * diff (letter N J a v) := by
  simp only [collect,Finsupp.lsum_apply,Finsupp.sum,LinearMap.comp_apply,LinearMap.mulRight_apply]

theorem collect_sum (t : Coord (Task N J a) W) :
    ∑ B ∈ J.powerset, collect N J a d R B t = endpoint (letter N J a) t := by
  simp only [collect_eval,endpoint,Finsupp.lsum_apply,Finsupp.sum,LinearMap.mulRight_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, (R v).total]

theorem collect_grade (B : Finset I) (t : Coord (Task N J a) W) :
    collect N J a d R B t ∈ enough N a B := by
  rw [collect_eval]
  exact Submodule.sum_mem _ (fun v _ => enough_push v.val ((R v).graded B _))

variable [IsFreeGroup W]
def piece (B : Finset I) : ZR W →ₗ[ℤ] ZR W :=
  let v := letter N J a
  (if B = doneSet J a then LinearMap.id - (endpoint v).comp (peel v) else 0)
    + (collect N J a d R B).comp (peel v)

theorem piece_eval (B : Finset I) (z : ZR W) :
    piece N J a d R B z =
      (if B = doneSet J a then z - endpoint (letter N J a) (peel (letter N J a) z) else 0)
      + collect N J a d R B (peel (letter N J a) z) := by
  by_cases e : B = doneSet J a <;> simp [piece,e]

theorem piece_sum (z : ZR W) : ∑ B ∈ J.powerset, piece N J a d R B z = z := by
  have he : doneSet J a ∈ J.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  simp only [piece_eval,Finset.sum_add_distrib,Finset.sum_ite_eq',he,ite_true,collect_sum,
    sub_add_cancel]

theorem piece_grade (B : Finset I) (z : ZR W) : piece N J a d R B z ∈ enough N a B := by
  rw [piece_eval]
  refine Submodule.add_mem _ ?_ (collect_grade _ _ _ _ _ B _)
  split
  · subst B; exact enough_free (fun _ hi => (Finset.mem_filter.mp hi).2) _
  · exact Submodule.zero_mem _

theorem piece_kill (i : I) (hn : (N i).Normal) (hi : i ∈ J) (B : Finset I) (hB : i ∉ B)
    (z : ZR W) (hz : a i = 0 ∨ z ∈ Kpow (N i).subtype (d+1)) :
    piece N J a d R B z = 0 := by
  let v := letter N J a
  have he : (B ≠ doneSet J a ∨ endpoint v (peel v z) = z) ∧
      ∀ r : Task N J a, dec a r.val.i i = 0 ∨ peel v z r ∈ Kpow (N i).subtype d := by
    by_cases ha : a i = 0
    · exact ⟨Or.inl (fun hb => hB (hb.symm ▸ Finset.mem_filter.mpr ⟨hi,ha⟩)),
        fun _ => Or.inl (by simp [dec,ha])⟩
    have hh := descend v (available N J a i hi (Nat.pos_of_ne_zero ha)) (hz.resolve_left ha)
    exact ⟨Or.inr hh.1,fun r => Or.inr (hh.2 r)⟩
  rw [piece_eval,collect_eval]
  refine (congrArg₂ (· + ·) (show _ = (0 : ZR W) from ?_) (show _ = (0 : ZR W) from ?_)).trans (zero_add _)
  · rcases he.1 with h | h
    · simp [h]
    · change endpoint (letter N J a) (peel (letter N J a) z) = z at h
      simp [h]
  · refine Finset.sum_eq_zero (fun r _ => ?_)
    rw [(R r).kill i hi B hB _ (he.2 r),zero_mul]

def stepPlan (hn : ∀ i ∈ J, (N i).Normal) : Plan N J a (d+1) :=
  ⟨piece N J a d R, piece_sum N J a d R, piece_grade N J a d R,
    fun i hi => piece_kill N J a d R i (hn i hi) hi⟩

theorem plan_exists (hn : ∀ i ∈ J, (N i).Normal) (h : ∑ j ∈ J, a j ≤ d) :
    Nonempty (Plan N J a d) := by
  induction d generalizing a with
  | zero =>
    have e : ∑ j ∈ J, a j = 0 := Nat.eq_zero_of_le_zero h
    exact ⟨basePlan N J a ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e)⟩
  | succ d ih =>
    let R : ∀ v : Task N J a, Plan N J (dec a v.val.i) d :=
      fun v => Classical.choice (ih _ (Nat.le_of_lt_succ (lt_of_lt_of_le (credit N J a v) h)))
    exact ⟨stepPlan N J a d R hn⟩

def uniform (hn : ∀ i ∈ J, (N i).Normal) (b : ℕ) :
    Plan N J (fun _ => b) (b * J.card) :=
  Classical.choice (plan_exists N J _ _ hn (by rw [Finset.sum_const_nat (m := b) (by simp),Nat.mul_comm]))

end
end XG.Col
#print axioms XG.Col.uniform
