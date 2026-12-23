import PvmPad

/-!
Le plongement des bases locales préserve l'état, les actions projectives
et les probabilités jointes à dimension locale commune.
-/
namespace XG.Binary.Factor
noncomputable section

variable {k m n D : ℕ} {d : Fin k → ℕ} (e : ∀ i, Fin (d i) ↪ Fin D)

def embed : Idx d ↪ BasisIdx k D where
  toFun a i := e i (a i)
  inj' _ _ h := funext fun i => (e i).injective (congrFun h i)

theorem embed_apply (a : Idx d) (i : Fin k) : embed e a i = e i (a i) := rfl

theorem embed_update (a : Idx d) (i : Fin k) (b : Fin (d i)) :
    Function.update (embed e a) i (e i b) = embed e (Function.update a i b) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [embed_apply,Function.update_self,Function.update_self]
  rw [embed_apply,Function.update_of_ne h,Function.update_of_ne h,embed_apply]

def inject (v : Hilbert d) : Space k D := by
  classical
  exact WithLp.toLp 2 fun a => if h : a ∈ Set.range (embed e) then v h.choose else 0

theorem inject_in (v : Hilbert d) (a : Idx d) : inject e v (embed e a) = v a := by
  classical
  have h : embed e a ∈ Set.range (embed e) := ⟨a,rfl⟩
  simp only [inject,WithLp.ofLp_toLp,dite_eq_left h,(embed e).injective h.choose_spec]

theorem inject_out (v : Hilbert d) {a : BasisIdx k D} (h : a ∉ Set.range (embed e)) :
    inject e v a = 0 := by
  classical
  simp only [inject,WithLp.ofLp_toLp,dite_eq_right h]

theorem norm_inject (v : Hilbert d) : ‖inject e v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  symm
  exact Fintype.sum_of_injective (embed e) (embed e).injective _ _
    (fun z hz => by rw [inject_out _ _ hz,norm_zero,zero_pow (by decide : 2 ≠ 0)])
    (fun z => by rw [inject_in])

private theorem outside_update {a : BasisIdx k D} (h : a ∉ Set.range (embed e))
    (i : Fin k) (hi : a i ∈ Set.range (e i)) (b : Fin D) :
    Function.update a i b ∉ Set.range (embed e) := by
  obtain ⟨c,hc⟩ := hi
  rintro ⟨a',ha⟩
  apply h
  refine ⟨Function.update a' i c,?_⟩
  rw [← embed_update,ha,hc,Function.update_idem,Function.update_eq_self]

theorem act_inject (i : Fin k) (A : Mat (d i)) (c : ℂ) (v : Hilbert d) :
    act (d := fun _ => D) i (pad (e i) A c) (inject e v) = inject e (act i A v) := by
  ext a
  rw [act_apply]
  by_cases ha : a ∈ Set.range (embed e)
  · obtain ⟨a,rfl⟩ := ha
    rw [inject_in,act_apply,embed_apply]
    symm
    exact Fintype.sum_of_injective (e i) (e i).injective _ _
      (fun z hz => by rw [pad_right _ _ _ _ hz,zero_mul])
      (fun z => by rw [pad_in,embed_update,inject_in])
  · rw [inject_out _ _ ha]
    by_cases hi : a i ∈ Set.range (e i)
    · apply Finset.sum_eq_zero
      intro b _
      rw [inject_out _ _ (outside_update _ ha _ hi b),mul_zero]
    · simp [pad_left _ _ _ hi,ite_mul,inject_out _ _ ha]

namespace Strategy
variable (M : Strategy k n d)

def enlarge : Strategy k n (fun _ => D) where
  ξ := inject e M.ξ
  unit := (norm_inject _ _).trans M.unit
  measure i x := (M.measure i x).enlarge (e i)

theorem enlarge_apply (i : Fin k) (x : Fin n) (b : Bool) (v : Hilbert d) :
    (M.enlarge e).toPVM.P i x b (inject e v) = inject e (M.toPVM.P i x b v) :=
  act_inject e _ _ _ _

theorem enlarge_joint (l : List (Fin k)) (x : Fin k → Fin n)
    (a : Fin k → Bool) (v : Hilbert d) :
    (l.map (fun i => (M.enlarge e).toPVM.P i (x i) (a i))).prod (inject e v) =
    inject e ((l.map (fun i => M.toPVM.P i (x i) (a i))).prod v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    rw [mul_apply_eq_comp,mul_apply_eq_comp]
    rw [ih,M.enlarge_apply]

variable (q : Table k m n) (t : Targets m) (p : Fin m → ℝ)

theorem probability_enlarge (j : Fin m) (a : Fin k → Bool) :
    (M.enlarge e).toPVM.probability q j a = M.toPVM.probability q j a := by
  unfold PVM.probability
  have he : (M.enlarge e).toPVM.ξ = inject e M.toPVM.ξ := rfl
  rw [he,M.enlarge_joint e _ (fun i => q i j) a _,norm_inject]

theorem win_enlarge : (M.enlarge e).toPVM.win q t p = M.toPVM.win q t p := by
  simp only [PVM.win,PVM.clause,M.probability_enlarge]

end Strategy

#print axioms XG.Binary.Factor.Strategy.probability_enlarge
#print axioms XG.Binary.Factor.Strategy.win_enlarge
end
end XG.Binary.Factor
