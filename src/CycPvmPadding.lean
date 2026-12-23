import CycPvmFactors
import PvmEmbed

/-! Any unused coordinates in an enlarged factor deterministically answer
zero. This preserves all joint probabilities, including on entangled states. -/
namespace XG.Cyclic.Factor
noncomputable section
open Binary.Factor (Mat Idx Hilbert pad pad_in pad_right pad_left pad_mul
  pad_adjoint inject norm_inject act_inject)

variable {k m n r D : ℕ} [NeZero r]

namespace Measurement
variable {d : ℕ} (e : Fin d ↪ Fin D) (M : Measurement d r)

private theorem add_zero_block : pad e 0 0 = 0 := by
  ext i j
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      rw [pad_in]; rfl
    rw [pad_right _ _ _ _ hj]; rfl
  · simp [pad_left _ _ _ hi]

private theorem pad_total :
    ∑ a, pad e (M.P a) (if a = 0 then 1 else 0) = 1 := by
  ext i j
  rw [Matrix.sum_apply,Matrix.one_apply]
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hj
      simp only [pad_in,← Matrix.sum_apply,M.total,Matrix.one_apply,e.injective.eq_iff]
    · have h : e i ≠ j := fun he => hj ⟨i,he⟩
      simp [pad_right _ _ _ _ hj,h]
  · simp only [pad_left _ _ _ hi]
    by_cases h : i = j <;> simp [h]

def enlarge : Measurement D r where
  P a := pad e (M.P a) (if a = 0 then 1 else 0)
  total := pad_total e M
  pair a b := by
    rw [pad_mul,M.pair]
    by_cases h : a = b
    · subst b
      by_cases ha : a = 0 <;> simp [ha]
    · by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => h (ha.trans hb.symm)
        simp [ha,hb,Ne.symm hb,add_zero_block]
      · simp [h,ha,add_zero_block]
  adj a := by
    rw [pad_adjoint,M.adj]
    by_cases h : a = 0 <;> simp [h]

end Measurement

variable {d : Fin k → ℕ} (e : ∀ i, Fin (d i) ↪ Fin D)

namespace Strategy
variable (M : Strategy k n r d)

def enlarge : Strategy k n r (fun _ => D) where
  ξ := inject e M.ξ
  unit := (norm_inject _ _).trans M.unit
  measure i x := (M.measure i x).enlarge (e i)

theorem enlarge_apply (i : Fin k) (x : Fin n) (a : ZMod r) (v : Hilbert d) :
    (M.enlarge e).toPVM.P i x a (inject e v) = inject e (M.toPVM.P i x a v) :=
  act_inject e _ _ _ _

theorem enlarge_joint (l : List (Fin k)) (x : Fin k → Fin n)
    (a : Fin k → ZMod r) (v : Hilbert d) :
    (l.map (fun i => (M.enlarge e).toPVM.P i (x i) (a i))).prod (inject e v) =
    inject e ((l.map (fun i => M.toPVM.P i (x i) (a i))).prod v) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    rw [mul_apply_eq_comp,mul_apply_eq_comp,ih,M.enlarge_apply]

variable (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

theorem probability_enlarge (j : Fin m) (a : Fin k → ZMod r) :
    (M.enlarge e).probability q j a = M.probability q j a := by
  rw [probability_eq,probability_eq]
  simp only [PVM.probability,PVM.project,id_eq]
  have he : (M.enlarge e).toPVM.ξ = inject e M.toPVM.ξ := rfl
  rw [he,M.enlarge_joint e _ (fun i => q i j) a _,norm_inject]

theorem clause_enlarge (j : Fin m) :
    (M.enlarge e).clause q t j = M.clause q t j := by
  simp only [clause,M.probability_enlarge]

theorem win_enlarge : (M.enlarge e).win q t p = M.win q t p := by
  simp only [win,M.clause_enlarge]

end Strategy

variable (q : Table k m n) (t : Targets m r) (p : Fin m → ℝ)

theorem tensor_iff : TensorPerfect q t ↔ Perfect q t := by
  refine ⟨perfect_of_tensor q t,?_⟩
  rintro ⟨d,hd,M,hM⟩
  let D := 1 + Finset.univ.sup d
  have le (i : Fin k) : d i ≤ D :=
    (Finset.le_sup (f := d) (Finset.mem_univ _)).trans (Nat.le_add_left _ _)
  let e (i : Fin k) : Fin (d i) ↪ Fin D := Fin.castLEEmb (le i)
  exact ⟨D,(atDim q t D).mpr ⟨by unfold D; omega,M.enlarge e,
    fun j => (M.clause_enlarge e _ _ j).trans (hM j)⟩⟩

theorem outcomes_eq :
    outcomes q t p =
      {z | ∃ D : ℕ, 0 < D ∧ ∃ M : Strategy k n r (fun _ => D), M.win q t p = z} := by
  ext z
  constructor
  · rintro ⟨d,hd,M,rfl⟩
    let D := 1 + Finset.univ.sup d
    have le (i : Fin k) : d i ≤ D :=
      (Finset.le_sup (f := d) (Finset.mem_univ _)).trans (Nat.le_add_left _ _)
    let e (i : Fin k) : Fin (d i) ↪ Fin D := Fin.castLEEmb (le i)
    exact ⟨D,by unfold D; omega,M.enlarge e,M.win_enlarge e _ _ _⟩
  · rintro ⟨D,hD,M,rfl⟩
    exact ⟨fun _ => D,fun _ => hD,M,rfl⟩

#print axioms Strategy.probability_enlarge
#print axioms tensor_iff
#print axioms outcomes_eq
end
end XG.Cyclic.Factor
